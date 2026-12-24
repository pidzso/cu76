// The kill table of Theorem 7.4 on the actual ballots, k = 10, q = 680, n = 6800, 17 candidates.
//
// The program builds the ballots of E(kappa) from the table and works from there with the definitions only: nu is
// computed by Hall's condition for every set of candidates, and the free sets, the winners of F and their
// intersection I follow. It tests that H is free at E_0 = E(kappa), lets one group add X (profile E_1), and finds
// for each of the 120 committees V that contain X a label Y inside V that is blocked, such that I(G) is not inside V
// after a second group has added Y (profile G). It first tests the table itself with code of its own.
//
// usage, from the folder with the subfolder data: kill_table_second [control-entry | control-group]
//
//	control-entry  the value of the entry {1 2 3 4} is replaced by the empty set; the claims on the table must fail
//	control-group  one voter adds the label Y instead of a group of q voters; the claim on the 120 committees
//	               must fail
package main

import (
	"encoding/json"
	"fmt"
	"math/bits"
	"os"
	"slices"
	"strings"
)

const (
	k, q, n = 10, 680, 6800
	s, b    = 3, 7
	m       = 17
	small   = 10 // candidates 0..6 are X, 7..9 are Q, 10..16 are the big candidates l0..l6
	setX    = 1<<7 - 1
	setQ    = 7 << 7
	setH    = 1<<small - 1
	setB    = 1<<b - 1
	all     = 1<<m - 1
)

var names = strings.Fields("1 2 3 4 5 6 7 y1 y2 y3 l0 l1 l2 l3 l4 l5 l6")

func text(S int) string {
	var r []string
	for i, c := range names {
		if S>>i&1 == 1 {
			r = append(r, c)
		}
	}
	return "{" + strings.Join(r, " ") + "}"
}

func size(S int) int { return bits.OnesCount(uint(S)) }

// profile: number of voters for each ballot, and what follows from it.
type profile struct {
	number  [all + 1]int
	voters  int
	inside  [all + 1]int32 // number of voters whose ballot is inside the set
	nu      [all + 1]int8  // nu(out(S))
	notFree [all + 1]bool
}

func (p *profile) supporters(S int) int { return p.voters - int(p.inside[all&^S]) }

func (p *profile) compute() {
	p.voters = 0
	for S, c := range p.number {
		p.inside[S] = int32(c)
		p.voters += c
	}
	for c := range m {
		for S := range p.inside {
			if S>>c&1 == 1 {
				p.inside[S] += p.inside[S&^(1<<c)]
			}
		}
	}
	able := 0 // candidates with at least q supporters
	for c := range m {
		if p.supporters(1<<c) >= q {
			able |= 1 << c
		}
	}
	funded := make([]bool, all+1)
	for S := range p.nu {
		C := able &^ S
		best := 0
		meetS := p.supporters(S)
		for D := 0; ; D = (D - C) & C { // subsets of C in increasing order
			ok := p.supporters(S|D)-meetS >= q*size(D)
			for x := D; ok && x != 0; x &= x - 1 {
				ok = funded[D&^(x&-x)]
			}
			funded[D] = ok
			if ok {
				best = max(best, size(D))
			}
			if D == C {
				break
			}
		}
		p.nu[S] = int8(best)
		p.notFree[S] = p.blocked(S)
		for x := S; x != 0; x &= x - 1 {
			p.notFree[S] = p.notFree[S] || p.notFree[S&^(x&-x)]
		}
	}
}

func (p *profile) blocked(S int) bool { return size(S)+int(p.nu[S]) >= k+1 }

// intersection returns the number of winners of F and their intersection.
func (p *profile) intersection() (int, int) {
	count, I := 0, all
	for W := range p.notFree {
		if size(W) == k && !p.notFree[W] {
			count++
			I &= W
		}
	}
	return count, I
}

// add lets a number of voters with empty ballots add Y.
func (p *profile) add(Y, voters int) *profile {
	r := &profile{number: p.number}
	r.number[0] -= voters
	r.number[Y] += voters
	r.compute()
	return r
}

var wrong []string

func claim[T comparable](name string, value, expected T) {
	fmt.Printf("%s: %v\n", name, value)
	if value != expected {
		wrong = append(wrong, name)
	}
}

func main() {
	var data struct{ Entries [][2]string }
	raw, err := os.ReadFile("data/kill_table_10.json")
	if err == nil {
		err = json.Unmarshal(raw, &data)
	}
	if err != nil {
		fmt.Println(err)
		os.Exit(2)
	}
	// kappa(S) for S inside H, as a set of big candidates; 1 << i stands for l_i
	table := map[string]int{}
	for _, e := range data.Entries {
		v := 0
		for _, l := range strings.Fields(e[1]) {
			v |= 1 << (l[1] - '0')
		}
		table[e[0]] = v
	}
	second := q // number of voters who add the label Y
	if len(os.Args) > 1 {
		switch os.Args[1] {
		case "control-entry":
			fmt.Println("control: the entry {1 2 3 4} gets the empty set")
			table["1 2 3 4"] = 0
		case "control-group":
			second = 1
			fmt.Println("control: one voter adds the label Y instead of a group")
		default:
			fmt.Println("usage: kill_table_second [control-entry | control-group]")
			os.Exit(2)
		}
	}
	var kappa [setH + 1]int
	missingEntries := 0
	for S := range kappa {
		inQ := size(S & setQ)
		switch {
		case size(S) <= s:
		case size(S) <= 6 && inQ <= 1:
			key := strings.Fields(strings.Trim(text(S&setX), "{}"))
			if inQ == 1 {
				key = append(key, "y")
			}
			v, ok := table[strings.Join(key, " ")]
			if !ok {
				missingEntries++
			}
			kappa[S] = v
		case size(S) == 4 && inQ == 2:
			kappa[S] = 1
		default:
			kappa[S] = setB
		}
	}
	claim("entries", len(table), 154)
	claim("sets without an entry", missingEntries, 0)
	notMonotone, tooSmall := 0, 0
	for S := range kappa {
		for T := S; ; T = (T - 1) & S {
			if kappa[T]&^kappa[S] != 0 {
				notMonotone++
			}
			if T == 0 {
				break
			}
		}
		if size(kappa[S]) < size(S)-s {
			tooSmall++
		}
	}
	claim("pairs of sets T inside S with kappa(T) not inside kappa(S)", notMonotone, 0)
	claim("failures of |kappa(S)| >= |S| - 3", tooSmall, 0)
	sets, without := 0, 0
	for P := 1; P <= setB; P++ {
		if size(P) > 3 {
			continue
		}
		sets++
		found := false
		for A := 0; A <= setX && !found; A++ {
			if size(A) != 4 || size(kappa[A]) != 1 || kappa[A]&^P != 0 {
				continue
			}
			z := setB &^ P
			for S := range kappa {
				if size(S) >= 4 && size(S) <= 6 && size(S&setQ) <= 1 && size(S&^A) <= 2 {
					z &^= kappa[S]
				}
			}
			found = z != 0
		}
		if !found {
			without++
		}
	}
	claim("sets P with 1 to 3 members", sets, 63)
	claim("sets P for which property (9) fails", without, 0)

	// the ballots of E(kappa)
	e0 := &profile{}
	rho := 0
	for l := range b {
		e0.number[1<<(small+l)] += q - 1
		for F := range kappa {
			if kappa[F]>>l&1 == 1 {
				continue
			}
			maximal := true
			for c := range small {
				if F>>c&1 == 0 && kappa[F|1<<c]>>l&1 == 0 {
					maximal = false
				}
			}
			if maximal {
				e0.number[1<<(small+l)|(setH&^F)]++
				rho++
			}
		}
	}
	nonEmpty := b*(q-1) + rho
	e0.number[0] = n - nonEmpty
	e0.compute()
	claim("voters", e0.voters, n)
	mostSmall := 0
	for c := range small {
		mostSmall = max(mostSmall, e0.supporters(1<<c))
	}
	fmt.Printf("q %d, rho %d, largest number of supporters of a small candidate %d (at most q-1 is needed)\n", q, rho, mostSmall)
	claim("b(q-1) + rho + 2q <= n", nonEmpty+2*q <= n, true)
	claim("every small candidate has at most q-1 supporters", mostSmall <= q-1, true)
	claim("H is a winner of F at E_0", !e0.notFree[setH], true)

	e1 := e0.add(setX, q)
	type result struct{ winners, I int }
	tried := map[int]result{}
	committees, notFree, excluded := 0, 0, 0
	used := map[int]bool{}
	for V := range e1.notFree {
		if size(V) != k || V&setX != setX {
			continue
		}
		committees++
		if e1.notFree[V] {
			notFree++
		}
		for Y := V; Y != 0; Y = (Y - 1) & V {
			// labels tried: inclusion-minimal blocked sets with at most 5 members
			if size(Y) > 5 || !e1.blocked(Y) || !minimal(e1, Y) {
				continue
			}
			r, ok := tried[Y]
			if !ok {
				g := e1.add(Y, second)
				if !g.blocked(Y) {
					panic("the label is not blocked after the group has added it")
				}
				r.winners, r.I = g.intersection()
				tried[Y] = r
			}
			if r.winners > 0 && r.I&^V != 0 {
				excluded++
				if !used[Y] {
					used[Y] = true
					fmt.Printf("  label %s: I(G) = %s, for example V = %s\n", text(Y), text(r.I), text(V))
				}
				break
			}
		}
	}
	claim("committees V that contain X", committees, 120)
	claim("of these, not free at E_1", notFree, 120)
	claim("of these, with a blocked label Y inside V and I(G) not inside V", excluded, 120)
	fmt.Println("labels tried:", len(tried), "labels used:", len(used))
	if len(wrong) > 0 {
		fmt.Println("RESULT: FAILS:", strings.Join(wrong, "; "))
		os.Exit(1)
	}
	fmt.Println("RESULT: all claims hold")
}

// minimal: no proper subset of the blocked set Y is blocked.
func minimal(p *profile, Y int) bool {
	var parts []int
	for x := Y; x != 0; x &= x - 1 {
		parts = append(parts, Y&^(x&-x))
	}
	return !slices.ContainsFunc(parts, func(S int) bool { return p.notFree[S] })
}
