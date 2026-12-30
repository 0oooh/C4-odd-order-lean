import OddExact
import OddBoundedError

/-!
# Referee checks for the odd-order four-cycle bound

The examples below fix the type of each headline claim independently
of the names of the intermediate predicates in the development.
-/
open SimpleGraph

#check Erdos614.sparse_two_iff
#check Erdos614.Odd.Small.graph_upper
#check Erdos614.Odd.Small.odd_upper
#check Erdos614.Odd.odd_lower
#check Erdos614.Odd.odd_exact
#check Erdos614.Odd.induced_exact

example (q : ℕ) (hodd : q % 2 = 1) (hq : 10^100 ≤ q) :
    extremalNumber (q^2+q) (cycleGraph 4) + q ≤ q*(q+1)^2/2 :=
  Erdos614.Odd.Small.odd_upper q hodd hq

example (q : ℕ) (hp : IsPrimePow q) (hodd : q % 2 = 1) :
    q*(q+1)^2/2 ≤ extremalNumber (q^2+q) (cycleGraph 4) + q :=
  Erdos614.Odd.odd_lower hp hodd

example (q : ℕ) (hp : IsPrimePow q) (hodd : q % 2 = 1) (hq : 10^100 ≤ q) :
    extremalNumber (q^2+q) (cycleGraph 4) = q*(q+1)^2/2 - q :=
  Erdos614.Odd.odd_exact hp hodd hq

#print axioms Erdos614.sparse_two_iff
#print axioms Erdos614.Odd.Small.graph_upper
#print axioms Erdos614.Odd.Small.odd_upper
#print axioms Erdos614.Odd.odd_lower
#print axioms Erdos614.Odd.odd_exact
#print axioms Erdos614.Odd.induced_exact
