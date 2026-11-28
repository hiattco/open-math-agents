// Standalone verifier for an ordered clique-cover trace on {1, ..., 212}.
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>

constexpr int size = 212;
using Points = std::bitset<size + 1>;

int read_byte(FILE* file) {
    int value = std::getc(file);
    if (value == EOF) throw std::runtime_error("premature end of trace");
    return value;
}

Points read_points(std::istream& input) {
    std::string line;
    if (!std::getline(input, line)) throw std::runtime_error("missing line of pins");
    std::istringstream tokens(line);
    Points result;
    for (std::string token; tokens >> token;) {
        std::size_t used;
        int p = std::stoi(token, &used);
        if (used != token.size() || p < 1 || p > size || result[p])
            throw std::runtime_error("invalid pin");
        result.set(p);
    }
    return result;
}

// For distinct unpinned x,y, the three possible midpoints give all conflicts.
bool conflict(const Points& pins, int x, int y) {
    int z = 2 * x - y;
    if (z >= 1 && z <= size && pins[z]) return true;
    z = 2 * y - x;
    if (z >= 1 && z <= size && pins[z]) return true;
    return (x + y) % 2 == 0 && pins[(x + y) / 2];
}

std::uint64_t verify(FILE* trace, const int target, const Points& pins, Points available) {
    const int need = target - int(pins.count());
    if (need <= 0) throw std::runtime_error("target reached");
    const int count = read_byte(trace);
    if (count == 0) {
        if (int(available.count()) >= need) throw std::runtime_error("invalid cardinality leaf");
        return 1;
    }
    if (count != int(available.count())) throw std::runtime_error("wrong number of vertices");

    int vertices[size], colors[size], color = 0, first = 0;
    Points seen;
    for (int i = 0; i < count; ++i) {
        int vertex = vertices[i] = read_byte(trace);
        colors[i] = read_byte(trace);
        if (vertex < 1 || vertex > size || seen[vertex] || !available[vertex])
            throw std::runtime_error("invalid or repeated vertex");
        seen.set(vertex);
        if (colors[i] == color + 1) {
            ++color;
            first = i;
        } else if (color == 0 || colors[i] != color) {
            throw std::runtime_error("invalid clique order");
        }
        for (int j = first; j < i; ++j)
            if (!conflict(pins, vertex, vertices[j]))
                throw std::runtime_error("compatible pair in clique");
    }
    if (seen != available) throw std::runtime_error("incomplete partition");

    std::uint64_t nodes = 1;
    // Try each possible last chosen vertex. Earlier cliques alone are too small.
    for (int i = count - 1; i >= 0 && colors[i] >= need; --i) {
        int vertex = vertices[i];
        available.reset(vertex);
        Points child = available;
        for (int j = 0; j < i; ++j)
            if (conflict(pins, vertex, vertices[j])) child.reset(vertices[j]);
        Points next_pins = pins;
        next_pins.set(vertex);
        nodes += verify(trace, target, next_pins, child);
    }
    return nodes;
}

int main(int argc, char** argv) {
    try {
        if (argc != 3 && argc != 4) throw std::runtime_error("usage: verify PINS TRACE [TARGET]");
        int target = argc == 4 ? std::stoi(argv[3]) : 44;
        if (target < 1 || target > size) throw std::runtime_error("invalid target");
        std::ifstream input(argv[1]);
        Points pins = read_points(input), excluded = read_points(input);
        if ((pins & excluded).any()) throw std::runtime_error("contradictory pins");
        Points available;
        for (int x = 1; x <= size; ++x) {
            if (pins[x] || excluded[x]) continue;
            bool permitted = true;
            for (int y = 1; y <= size && permitted; ++y)
                if (pins[y] && conflict(pins, x, y)) permitted = false;
            if (permitted) available.set(x);
        }
        FILE* trace = std::fopen(argv[2], "rb");
        if (!trace) throw std::runtime_error("missing trace");
        auto nodes = verify(trace, target, pins, available);
        if (std::getc(trace) != EOF || std::ferror(trace))
            throw std::runtime_error("trailing data or read error");
        std::fclose(trace);
        std::cout << "verified upper bound " << target - 1 << "; checked " << nodes << " nodes\n";
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
