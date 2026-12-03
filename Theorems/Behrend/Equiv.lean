import Theorems.Behrend.A
import Theorems.Behrend.B

namespace TuriMath.Behrend

/-- The two notions of "primitive" agree. -/
lemma prim_iff (A : Finset ℕ) :
    IsAntichain (· ∣ ·) (A : Set ℕ) ↔ B.IsPrimitive A := by
  constructor
  · intro h a ha b hb hab
    by_contra hne
    exact h (by simpa using ha) (by simpa using hb) hne hab
  · intro h a ha b hb hne hab
    exact hne (h a (by simpa using ha) b (by simpa using hb) hab)

/-- Statements A and B match: same hypotheses, same conclusion, termwise. -/
theorem equiv : A.Statement ↔ B.Statement := by
  unfold A.Statement B.Statement B.logDensity
  constructor
  · rintro ⟨C, N, h⟩
    exact ⟨C, N, fun n hn S hS hp => h n hn S hS ((prim_iff S).2 hp)⟩
  · rintro ⟨C, N, h⟩
    exact ⟨C, N, fun n hn S hS hp => h n hn S hS ((prim_iff S).1 hp)⟩

end TuriMath.Behrend
