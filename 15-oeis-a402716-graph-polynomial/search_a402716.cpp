#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <string>
#include <random>
#include <utility>
#include <vector>

using Mask = uint32_t;
using Count = uint64_t;

Count target(int n) {
    Count best = std::numeric_limits<Count>::max();
    for (int k = 1; k <= n; ++k) {
        int q = (n-k)/k, r = (n-k)%k;
        Count value = (Count{1} << k) - k - 1;
        value += (Count{1} << (k-1)) *
            ((k-r)*((Count{1} << q)-1) + r*((Count{1} << (q+1))-1));
        best = std::min(best, value);
    }
    return best;
}

struct Graph {
    int n;
    Mask full;
    std::vector<Mask> adj;
    std::vector<int32_t> euler;
    int score = 0;

    explicit Graph(int order, bool cache = true) : n(order), full((Mask{1} << n)-1),
        adj(n), euler(cache ? full+1 : 0) {}

    void toggle(int u, int v) {
        adj[u] ^= Mask{1} << v;
        adj[v] ^= Mask{1} << u;
    }

    bool connected() const {
        Mask seen = 1, todo = 1;
        while (todo) {
            int u = std::countr_zero(todo);
            todo &= todo-1;
            todo |= adj[u] & ~seen;
            seen |= adj[u];
        }
        return seen == full;
    }

    void evaluate() {
        score = 0;
        euler[0] = 1;
        for (Mask s = 1; s <= full; ++s) {
            int v = std::countr_zero(s);
            Mask rest = s & (s-1);
            euler[s] = euler[rest] - euler[rest & ~adj[v]];
            score += euler[s] != 0;
        }
    }

    int edge_delta(int u, int v, bool apply = false) {
        // Only independent sets containing both endpoints change their status.
        Mask pair = (Mask{1} << u) | (Mask{1} << v);
        Mask outside = full & ~(pair | adj[u] | adj[v]);
        Mask available = full ^ pair;
        int sign = (adj[u] & (Mask{1} << v)) ? 1 : -1;
        int delta = 0;
        Mask subset = available;
        do {
            auto& old = euler[subset | pair];
            int updated = old + sign*euler[subset & outside];
            delta += (updated != 0) - (old != 0);
            if (apply) old = updated;
            if (subset == 0) break;
            subset = (subset-1) & available;
        } while (true);
        if (apply) {
            score += delta;
            toggle(u, v);
        }
        return delta;
    }

    void print(Count value) const {
        std::cout << "n=" << n << " f=" << value << " edges=";
        for (int u = 0; u < n; ++u)
            for (int v = u+1; v < n; ++v)
                if (adj[u] & (Mask{1} << v)) std::cout << ' ' << u << '-' << v;
        std::cout << std::endl;
    }
};

void walk(int n, int runs, int steps, uint64_t seed) {
    std::mt19937_64 random(seed);
    auto unit = [&]() { return std::generate_canonical<double, 53>(random); };
    Graph g(n);
    int best = std::numeric_limits<int>::max();
    for (int run = 0; run < runs; ++run) {
        std::fill(g.adj.begin(), g.adj.end(), 0);
        if (run % 4 == 0) {
            for (int i = 1; i < n; ++i) g.toggle(i, random()%i);
        } else {
            int k = std::clamp(int(std::sqrt(n)) + run%5 - 2, 2, n-1);
            for (int i = 0; i < k; ++i)
                for (int j = i+1; j < k; ++j) g.toggle(i, j);
            for (int i = k; i < n; ++i) g.toggle(i, (i-k)%k);
        }
        g.evaluate();
        for (int step = 0; step <= steps; ++step) {
            if (g.score < best) {
                best = g.score;
                g.print(best);
                if (Count(best) < target(n)) return;
            }
            int u = random()%n, v = random()%(n-1);
            if (v >= u) ++v;
            Mask bit = Mask{1} << v;
            if (g.adj[u] & bit) {
                g.toggle(u, v);
                bool stays_connected = g.connected();
                g.toggle(u, v);
                if (!stays_connected) continue;
            }
            double temperature = std::max(0.25, target(n)*0.12*(1.0-double(step)/steps));
            int delta = g.edge_delta(u, v);
            if (delta <= 0 || unit() < std::exp(-delta/temperature)) g.edge_delta(u, v, true);
        }
    }
}

Count canonical(const Graph& g) {
    std::vector<int> order(g.n);
    std::iota(order.begin(), order.end(), 0);
    auto degree = [&](int v) { return std::popcount(g.adj[v]); };
    std::sort(order.begin(), order.end(), [&](int a, int b) {
        return std::pair(degree(a), a) < std::pair(degree(b), b);
    });
    Count best = std::numeric_limits<Count>::max();
    auto permute = [&](auto&& self, int start) -> void {
        if (start == g.n) {
            Count code = 0;
            int bit = 0;
            for (int v = 1; v < g.n; ++v)
                for (int u = 0; u < v; ++u, ++bit)
                    if (g.adj[order[v]] & (Mask{1} << order[u])) code |= Count{1} << bit;
            best = std::min(best, code);
            return;
        }
        int end = start+1;
        while (end < g.n && degree(order[start]) == degree(order[end])) ++end;
        do {
            self(self, end);
        } while (std::next_permutation(order.begin()+start, order.begin()+end));
    };
    permute(permute, 0);
    return best;
}

Graph decode(int n, Count code) {
    Graph g(n);
    for (int v = 1; v < n; ++v)
        for (int u = 0; u < v; ++u, code >>= 1)
            if (code & 1) g.toggle(u, v);
    return g;
}

bool is_cut(const Graph& g, int v) {
    Mask allowed = g.full ^ (Mask{1} << v);
    Mask seen = allowed & -allowed, todo = seen;
    while (todo) {
        int u = std::countr_zero(todo);
        todo &= todo-1;
        todo |= g.adj[u] & allowed & ~seen;
        seen |= todo;
    }
    return seen != allowed;
}

struct CoreSearch {
    const Graph& graph;
    int n_min, n_max;
    std::vector<std::vector<std::pair<Mask, Count>>> terms;
    std::vector<int> leaves, mandatory;
    std::vector<Count> products, limits;
    std::vector<std::vector<Count>> suffix_cost;
    Count nodes = 0;

    CoreSearch(const Graph& g, int lo, int hi) : graph(g), n_min(lo), n_max(hi),
        terms(g.n), leaves(g.n), mandatory(g.n), products(g.full+1), limits(hi+1),
        suffix_cost(g.n+1, std::vector<Count>(hi+1, Count{1} << 62)) {
        for (int n = lo; n <= hi; ++n) limits[n] = target(n);
        for (int v = 0; v < g.n; ++v) mandatory[v] = !is_cut(g, v);
        // The zeta transform counts supported subsets of each available core mask.
        std::vector<int> support(g.full+1);
        for (Mask s = 0; s <= g.full; ++s) support[s] = g.euler[s] != 0;
        for (int v = 0; v < g.n; ++v)
            for (Mask s = 0; s <= g.full; ++s)
                if (s & (Mask{1} << v)) support[s] += support[s ^ (Mask{1} << v)];
        for (Mask s = 1; s <= g.full; ++s) {
            Mask neighbors = 0;
            for (Mask bits = s; bits; bits &= bits-1)
                neighbors |= g.adj[std::countr_zero(bits)];
            if (s & neighbors) continue;
            int v = std::bit_width(s)-1;
            Count coefficient = (Count{1} << std::popcount(neighbors)) * support[g.full ^ (s | neighbors)];
            terms[v].emplace_back(s ^ (Mask{1} << v), coefficient);
        }
        // Singleton leaf terms lower-bound any completion of a partial allocation.
        suffix_cost[g.n][0] = 0;
        for (int v = g.n-1; v >= 0; --v) {
            Count solo = terms[v][0].second;
            for (int left = 0; left <= n_max-g.n; ++left)
                for (int count = mandatory[v]; count <= left; ++count) {
                    Count cost = solo*((Count{1} << count)-1) + suffix_cost[v+1][left-count];
                    suffix_cost[v][left] = std::min(suffix_cost[v][left], cost);
                }
        }
        products[0] = 1;
    }

    bool visit(int v, int left, Count score, int n) {
        ++nodes;
        if (score + suffix_cost[v][left] >= limits[n]) return false;
        if (v == graph.n) {
            graph.print(score);
            std::cout << "expanded n=" << n << " target=" << limits[n] << " leaves=";
            for (int count : leaves) std::cout << ' ' << count;
            std::cout << std::endl;
            return true;
        }
        Count slope = 0;
        for (auto [s, coefficient] : terms[v]) slope += coefficient*products[s];
        int last = v+1 == graph.n ? left : n_max;
        int first = v+1 == graph.n ? left : mandatory[v];
        if (first < mandatory[v]) return false;
        Mask flag = Mask{1} << v;
        for (int count = first; count <= std::min(left, last); ++count) {
            Count weight = (Count{1} << count)-1;
            Count subtotal = score + slope*weight;
            if (subtotal >= limits[n]) break;
            if (subtotal + suffix_cost[v+1][left-count] >= limits[n]) continue;
            leaves[v] = count;
            for (Mask s = 0; s < flag; ++s) products[s | flag] = products[s]*weight;
            if (visit(v+1, left-count, subtotal, n)) return true;
        }
        return false;
    }

    bool run() {
        for (int n = std::max(graph.n, n_min); n <= n_max; ++n)
            if (visit(0, n-graph.n, graph.score, n)) return true;
        return false;
    }
};

void cores(int max_core, int lo, int hi) {
    std::set<Count> codes{0};
    for (int k = 2; k <= max_core; ++k) {
        std::set<Count> next;
        for (Count code : codes) {
            Graph previous = decode(k-1, code);
            Graph g(k, false);
            for (Mask neighbors = 1; neighbors < (Mask{1} << (k-1)); ++neighbors) {
                std::copy(previous.adj.begin(), previous.adj.end(), g.adj.begin());
                g.adj[k-1] = 0;
                for (Mask bits = neighbors; bits; bits &= bits-1)
                    g.toggle(std::countr_zero(bits), k-1);
                next.insert(canonical(g));
            }
        }
        codes = std::move(next);
        Count nodes = 0;
        for (Count code : codes) {
            Graph g = decode(k, code);
            g.evaluate();
            CoreSearch search(g, lo, hi);
            if (search.run()) return;
            nodes += search.nodes;
        }
        std::cout << "core order=" << k << " graphs=" << codes.size()
                  << " search nodes=" << nodes << std::endl;
    }
}

int main(int argc, char** argv) {
    if (argc == 5 && std::string(argv[1]) == "cores") {
        int core = std::atoi(argv[2]);
        int low = std::atoi(argv[3]);
        int high = std::atoi(argv[4]);
        if (core < 2 || core > 10 || low < 2 || high < low || high > 50) return 2;
        cores(core, low, high);
        return 0;
    }
    if (argc != 5) {
        std::cerr << "usage: search_a402716 order restarts steps seed\n"
                  << "   or: search_a402716 cores max_core min_order max_order\n";
        return 2;
    }
    int n = std::atoi(argv[1]);
    int runs = std::atoi(argv[2]);
    int steps = std::atoi(argv[3]);
    if (n < 2 || n > 26 || runs < 1 || steps < 1) return 2;
    walk(n, runs, steps, std::strtoull(argv[4], nullptr, 10));
}
