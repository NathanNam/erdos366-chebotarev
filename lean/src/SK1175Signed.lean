import SK1162Local

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Gauss Real
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {e : K →+* F} {A : Gauss.System e} (Z : Zoom A)
    {v : FinPlace K} {κ : ℝ}
    (f : ∀ j, A.Ω v (κ / Z.b j) → ℝ)


theorem lower1175 {B : ℝ} (hB : 0 ≤ B) (hf : ∀ᶠ j in Z.U, ∀ x, |f j x| ≤ B)
    (g : Z.Z v κ → ℝ) (hg : Mean.Bdd g)
    (h : ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in Z.U, g z ≤ f j (Z.pr z j) + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in Z.U, Z.mean v κ g ≤ A.mean v _ (f j) + ε := by
  let u := fun j => ∀ x, |f j x| ≤ B
  let p := fun j x => if u j then B + f j x else B
  have hu : ∀ᶠ j in Z.U, u j := hf
  have hp (j x) : 0 ≤ p j x ∧ p j x ≤ B+B := by
    dsimp only [p]
    split
    · rename_i hj
      have hv := abs_le.mp (hj x)
      constructor <;> linarith
    constructor <;> linarith
  have hbd (j) : Mean.Bdd (p j) := .of_interval (fun x => (hp j x).1) (fun x => (hp j x).2)
  have hh (z : Z.Z v κ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in Z.U, B + g z ≤ p j (Z.pr z j) + ε := by
    filter_upwards [hu,h z ε hε] with j hj hs
    simp only [p,hj,↓reduceIte]
    linarith
  intro ε hε
  filter_upwards [hu,Z.fatou p hbd (fun j x => (hp j x).1)
      (g:=fun z => B + g z) ((Mean.Bdd.const B).add hg) hh ε hε] with j hj ha
  simp only [p,hj,↓reduceIte,Mean.add,Mean.const] at ha
  linarith

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lower1175
