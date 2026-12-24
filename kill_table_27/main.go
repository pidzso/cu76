// The kill table of Section 7.4 (Theorem D(b)), k = 27, s = 8, b = 19, tested on all 2^27 sets of small candidates.
//
// The table is built from the text: X = Z_19 (bits 0 to 18), Q has 8 members (bits 19 to 26), D_a are the translates
// of the non-zero squares modulo 19, and rules (I) to (V) give kappa(S) as a set of big candidates beta_0 .. beta_18.
// The lower bound of Lemma 7.2(b) for g at E_2 gives sets that are certainly blocked. A big candidate can be missing
// from some winner of F at E_2 only if it is in kappa(S) for a set S without such a subset. The program lists these
// candidates and then looks for a committee V_2 that contains Y and I(E_2) and passes the test for JR of the proof.
//
// usage: kill_table_27 [control-IV | control-groups]
//
//	control-IV      rule (IV) is left out; committees V_2 must appear in the case that P is empty
//	control-groups  five groups add Y instead of six; the claims on I(E_2) must fail
//
// Two arrays with 2^27 entries, 640 MiB together; two threads.
package main

import (
	"fmt"
	"math/bits"
	"os"
	"sync"
)

const (
	k, s, b = 27, 8, 19
	total   = uint32(1) << 27 // number of sets of small candidates
	setX    = uint32(1)<<19 - 1
	setQ    = uint32(255) << 19
	setB    = uint32(1)<<19 - 1
)

var D, N [19]uint32
var ruleIV = true

func beta(a int) uint32 { return 1 << (a % 19) }

func kappa(S uint32) uint32 {
	size, inQ := bits.OnesCount32(S), bits.OnesCount32(S&setQ)
	if size <= 8 { // (I)
		return 0
	}
	if inQ <= 1 && size <= 11 { // (II); for size >= 12 no S \ D_a has at most 2 members
		for a := range 19 {
			if bits.OnesCount32(S&^D[a]) <= 2 {
				return []uint32{beta(a), beta(a) | beta(a+1), N[a]}[size-9]
			}
		}
	}
	switch { // (III)
	case size == 9 && (inQ == 6 || inQ == 7):
		return beta(0)
	case size == 10 && inQ == 7:
		return beta(0) | beta(1)
	}
	if ruleIV {
		switch {
		case size == 9 && inQ == 8:
			return beta(2)
		case size == 10 && inQ == 8:
			return beta(0) | beta(2)
		}
	}
	return setB // (V)
}

// halves runs f on the two halves of the range of all sets.
func halves(f func(part int, from, to uint32)) {
	var wg sync.WaitGroup
	wg.Go(func() { f(0, 0, total/2) })
	wg.Go(func() { f(1, total/2, total) })
	wg.Wait()
}

func members(S uint32) (r []int) {
	for ; S != 0; S &= S - 1 {
		r = append(r, bits.TrailingZeros32(S))
	}
	return
}

func main() {
	groups, mode := 6, ""
	if len(os.Args) > 1 {
		mode = os.Args[1]
	}
	switch mode {
	case "":
	case "control-IV":
		ruleIV = false
		fmt.Println("control: rule (IV) is left out")
	case "control-groups":
		groups = 5
		fmt.Println("control: five groups add Y instead of six")
	default:
		fmt.Println("usage: kill_table_27 [control-IV | control-groups]")
		os.Exit(2)
	}
	fails := 0
	for a := range 19 {
		for x := 1; x < 19; x++ {
			D[a] |= 1 << ((a + x*x) % 19)
		}
		N[a] = beta(a) | beta(a+1) | beta(a+2)
	}
	fmt.Println("D_0 =", members(D[0]))
	badPairs := 0
	for a := range 19 {
		for c := range a {
			if bits.OnesCount32(D[a]) != 9 || bits.OnesCount32(D[a]&D[c]) != 4 {
				badPairs++
			}
		}
	}
	fmt.Println("pairs of sets D_a that do not meet in 4 elements:", badPairs)

	table := make([]uint32, total)
	halves(func(_ int, from, to uint32) {
		for S := from; S < to; S++ {
			table[S] = kappa(S)
		}
	})
	var notMonotone, tooSmall, special [2]int
	halves(func(part int, from, to uint32) {
		for S := from; S < to; S++ {
			value, size := table[S], bits.OnesCount32(S)
			if bits.OnesCount32(value) < size-s {
				tooSmall[part]++
			}
			if size >= 9 && value != setB {
				special[part]++
			}
			for x := S; x != 0; x &= x - 1 {
				if table[S&^(x&-x)]&^value != 0 {
					notMonotone[part]++
					break
				}
			}
		}
	})
	fmt.Println("sets S tested:", total, "- of types (II) to (IV):", special[0]+special[1])
	fmt.Println("failures of monotonicity:", notMonotone[0]+notMonotone[1])
	fmt.Println("failures of |kappa(S)| >= |S| - 8:", tooSmall[0]+tooSmall[1])
	fails += badPairs + notMonotone[0] + notMonotone[1] + tooSmall[0] + tooSmall[1]

	g := make([]uint8, total) // lower bound for the largest g(S') over the subsets S' of S
	test := func(name string, small, big, allowed uint32) {
		halves(func(_ int, from, to uint32) {
			for S := from; S < to; S++ {
				v := bits.OnesCount32(S) + b - bits.OnesCount32(table[S])
				if S&setX == 0 {
					v++
				}
				if S&small == 0 {
					v += groups
				}
				g[S] = uint8(v)
			}
		})
		for c := range 27 {
			bit := uint32(1) << c
			halves(func(_ int, from, to uint32) {
				if c == 26 { // the two halves are the sets without and with this candidate
					if from == 0 {
						return
					}
				}
				for S := from; S < to; S++ {
					if S&bit != 0 && g[S&^bit] > g[S] {
						g[S] = g[S&^bit]
					}
				}
			})
		}
		var open [2]uint32
		halves(func(part int, from, to uint32) {
			for S := from; S < to; S++ {
				if g[S] <= k {
					open[part] |= table[S]
				}
			}
		})
		missable := open[0] | open[1]
		// V_2 contains Y and all big candidates that are not missable. With S the small candidates of V_2 and J the
		// missing big ones, |J| = |S| - 8 and, by JR, J is inside kappa(S).
		var found [2]int
		halves(func(part int, from, to uint32) {
			for S := from; S < to; S++ {
				size := bits.OnesCount32(S)
				if S&small == small && size >= s && bits.OnesCount32(table[S]&missable&^big) >= size-s {
					found[part]++
				}
			}
		})
		ok := missable&^allowed == 0 && found[0]+found[1] == 0
		if !ok {
			fails++
		}
		fmt.Printf("%s: big candidates possibly outside I(E_2): %v, inside the claimed set: %v; sets S for a committee V_2: %d\n",
			name, members(missable), missable&^allowed == 0, found[0]+found[1])
	}
	last := 19
	if mode != "" {
		last = 1
	}
	for a := range last {
		test(fmt.Sprintf("case P not empty, a = %d", a), D[a], beta(a), N[a])
	}
	for x := range last {
		test(fmt.Sprintf("case P empty, x_0 = %d", x), setQ|1<<x, 0, beta(0)|beta(1))
	}
	if fails > 0 {
		fmt.Println("RESULT: FAILS")
		os.Exit(1)
	}
	fmt.Println("RESULT: all claims hold")
}
