/-! Integer comparison for the first reported A377090 bound violation.
The Taylor denominator is 17!, and the numerator clears that denominator
from the degree-17 Taylor polynomial for exp at 13. -/

namespace HaslerLogCertificate

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

def taylorNumerator (x : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * taylorNumerator x n + x ^ (n + 1)

theorem exp13_lower_certificate :
    370315 * factorial 17 < taylorNumerator 13 17 := by
  decide

theorem deviation_comparison :
    4 * 13 < 2 * 185183 - 370313 := by
  decide

#print axioms exp13_lower_certificate
#print axioms deviation_comparison

end HaslerLogCertificate
