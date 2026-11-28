// Clique-cover branch and bound for three-term progression-free subsets of [1,212].
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>

constexpr int size = 212;
struct Mask {
    std::array<std::uint64_t, 4> words{};
    void add(int v) { words[v / 64] |= std::uint64_t{1} << (v % 64); }
    void remove(int v) { words[v / 64] &= ~(std::uint64_t{1} << (v % 64)); }
    bool any() const { return words[0] | words[1] | words[2] | words[3]; }
    int count() const {
        int result = 0;
        for (auto word : words) result += std::popcount(word);
        return result;
    }
    Mask intersect(const Mask& other) const {
        Mask result;
        for (int i = 0; i < 4; ++i) result.words[i] = words[i] & other.words[i];
        return result;
    }
    Mask without(const Mask& other) const {
        Mask result;
        for (int i = 0; i < 4; ++i) result.words[i] = words[i] & ~other.words[i];
        return result;
    }
    void unite(const Mask& other) {
        for (int i = 0; i < 4; ++i) words[i] |= other.words[i];
    }
    template<typename F> void each(F visit) const {
        for (int i = 0; i < 4; ++i)
            for (auto word = words[i]; word; word &= word - 1)
                visit(i * 64 + std::countr_zero(word));
    }
};

using Graph = std::array<Mask, size + 1>;
Mask completes[size + 1][size + 1];
std::uint64_t nodes = 0, terminal = 0;
std::ofstream trace;
bool emit_trace = false;
int target = 44;

bool search(Mask pins, Mask available, const Graph& conflicts) {
    ++nodes;
    int need = target - pins.count();
    if (need <= 0) {
        std::cout << "SAT";
        pins.each([](int v) { std::cout << ' ' << v; });
        std::cout << '\n';
        return true;
    }
    if (available.count() < need) {
        ++terminal;
        if (emit_trace) trace.put(0);
        return false;
    }

    // Greedily extract cliques. Ascending vertex order breaks degree ties.
    Mask uncolored = available;
    int vertex[size], color[size], n = 0, colors = 0;
    while (uncolored.any()) {
        ++colors;
        Mask candidates = uncolored;
        while (candidates.any()) {
            int best = -1, highest = -1;
            candidates.each([&](int v) {
                int degree = candidates.intersect(conflicts[v]).count();
                if (degree > highest) { best = v; highest = degree; }
            });
            vertex[n] = best;
            color[n++] = colors;
            uncolored.remove(best);
            candidates = candidates.intersect(conflicts[best]);
        }
    }
    if (emit_trace) {
        trace.put(static_cast<char>(n));
        for (int i = 0; i < n; ++i) {
            trace.put(static_cast<char>(vertex[i]));
            trace.put(static_cast<char>(color[i]));
        }
    }

    for (int i = n - 1; i >= 0 && color[i] >= need; --i) {
        int v = vertex[i];
        available.remove(v);
        Mask smaller = available.without(conflicts[v]), next_pins = pins;
        next_pins.add(v);
        Graph next_graph;
        smaller.each([&](int w) {
            next_graph[w] = conflicts[w];
            next_graph[w].unite(completes[w][v]);
        });
        if (search(next_pins, smaller, next_graph)) return true;
    }
    if (colors < need) ++terminal;
    return false;
}

Mask read_points(std::istream& input) {
    std::string line;
    if (!std::getline(input, line)) throw std::runtime_error("missing pin line");
    std::istringstream tokens(line);
    Mask result;
    for (std::string token; tokens >> token;) {
        std::size_t used;
        int v = std::stoi(token, &used);
        if (used != token.size() || v < 1 || v > size) throw std::runtime_error("invalid pin");
        result.add(v);
    }
    return result;
}

int main(int argc, char** argv) {
    try {
        if (argc < 2 || argc > 4) throw std::runtime_error("usage: solve PINS [TRACE|-] [TARGET]");
        if (argc == 4) target = std::stoi(argv[3]);
        if (target < 1 || target > size) throw std::runtime_error("invalid target");
        if (argc >= 3 && std::string(argv[2]) != "-") {
            trace.open(argv[2], std::ios::binary);
            if (!trace) throw std::runtime_error("cannot open trace");
            emit_trace = true;
        }
        std::ifstream input(argv[1]);
        Mask pins = read_points(input), excluded = read_points(input), available;
        if (pins.intersect(excluded).any()) throw std::runtime_error("contradictory pins");
        for (int a = 1; a <= size; ++a) {
            available.add(a);
            for (int b = a + 1; b <= size; ++b) {
                for (int c : {2 * a - b, 2 * b - a, (a + b) % 2 == 0 ? (a + b) / 2 : 0}) {
                    if (c >= 1 && c <= size) {
                        completes[a][b].add(c);
                        completes[b][a].add(c);
                    }
                }
            }
        }
        available = available.without(pins).without(excluded);
        pins.each([&](int u) {
            pins.each([&](int v) {
                if (pins.intersect(completes[u][v]).any())
                    throw std::runtime_error("pins already contain a progression");
                available = available.without(completes[u][v]);
            });
        });
        Graph conflicts;
        available.each([&](int v) {
            pins.each([&](int p) { conflicts[v].unite(completes[p][v]); });
        });
        bool found = search(pins, available, conflicts);
        if (emit_trace) {
            trace.close();
            if (!trace) throw std::runtime_error("trace write error");
        }
        std::cout << (found ? "found" : "UNSAT") << " nodes " << nodes
                  << " terminal " << terminal << '\n';
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
