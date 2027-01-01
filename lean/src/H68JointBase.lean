import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

namespace Erdos366.Raise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Set Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : ι → Type} {A : ∀ i, Env (X i)}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {I : Sector} {θ : ℝ} {R₀ R₁ Rm : Read L A}

/-- The intermediate top on the segment from x to y. -/
def mix (θ x y : ℝ) := (1-θ)*x + θ*y

/-- Three readings in one fixed context. A moving reading records its
actual probe, typed argument, fixed floor probe Q and two endpoint shifts.
A separate tap may vary on any fixed argument. Neither independence
nor separate context letters are required. -/
inductive Joint (θ : ℝ) : Read L A → Read L A → Read L A → Prop where
  | fixed (R : Read L A) : Joint θ R R R
  | move {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
      {I : Sector} {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
      (P Q : Probe L I Y) (x y z : Plane) (hz : z = (1-θ) • x + θ • y) :
      Joint θ (((P.shift x) ⊔ Q).read f : Read L A)
        (((P.shift y) ⊔ Q).read f) (((P.shift z) ⊔ Q).read f)
  | tap {Y : ι → Type} (f : ∀ i, X i → Y i)
      (x y z : Plane) (hz : z = (1-θ) • x + θ • y) :
      Joint θ (Read.tap x f : Read L A) (Read.tap y f) (Read.tap z f)

theorem restored [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (P : Probe L I Y) (a T x y θ : ℝ) :
    Joint θ (((P.shift (up (x-T))) ⊔ Probe.tap (up a)).read f : Read L A)
      (((P.shift (up (y-T))) ⊔ Probe.tap (up a)).read f)
      (((P.shift (up (mix θ x y-T))) ⊔ Probe.tap (up a)).read f) := by
  apply Joint.move hf P (Probe.tap (up a))
  rw [← up_mul,← up_mul,← up_add,mix]
  congr 1
  ring

theorem extra (f : ∀ i, X i → Y i) (x y θ : ℝ) :
    Joint θ (Read.tap (up x) f : Read L A) (Read.tap (up y) f)
      (Read.tap (up (mix θ x y)) f) :=
  Joint.tap f _ _ _ (by rw [← up_mul,← up_mul,← up_add,mix])

end
end Erdos366.Raise
