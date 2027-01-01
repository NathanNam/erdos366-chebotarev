import SK229Tensor
import SK229Walk
import SK229Normalize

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



open WindowPrice
open scoped BigOperators
variable {C D : Type} [Fintype C] [Fintype D] (r : Readings E C G)
  (M : Matrix D C (𝓞 E)) (pr : Finset Nat.Primes) (l : ℕ)

/-- One fresh literal on an actual batch assignment in an ordered
sweep. All preceding rows, including strict product predecessors,
are available through the target height. -/
def step229 (v : FinPlace E) (ord : cells229 r D ≃ Fin (Fintype.card (cells229 r D)))
    (s t w : Fin r.A × D → ℝ) (R e : ℝ) : Prop :=
  ∀ i : cells229 r D, ∀ κ : ℝ, 0 < κ → ∀ Z : ScaledModel v κ,
  let X := (readings229 (prior228 r pr l) (row229 r M)
    (state229 ord (fun j => s j.1) (fun j => t j.1) (ord i).val)).read Z
  let row (j : cells229 r D) (a : ℝ) : Read Z.series (fun _ => r.env) :=
    Read.tap (up a)
      (fun _ => signal r j.1.1 j.2 (M j.1.2))
  row i (s i.1) ≤ X →
  (∀ j, ord j < ord i → row j (t i.1) ≤ X) →
  (X ⊔ row i (t i.1)).cost - X.cost ≤
    Asymptotic.const Z.U (r.out.mass * ((t i.1 - s i.1) * (w i.1 + R) + e))

omit [IsGalois ℚ E] in
theorem raise229 [Nonempty D] (sys : WindowPrice.System E)
    (v : FinPlace E) (hp : (prior228 r pr l).Pure)
    (ord : cells229 r D ≃ Fin (Fintype.card (cells229 r D)))
    (s t w : Fin r.A × D → ℝ) (R e c : ℝ)
    (hst : s ≤ t) (ha : Antitone (fun k => t (ord.symm k).1))
    (h : step229 r M pr l v ord s t w R e) :
    value228 r sys pr l M c t - value228 r sys pr l M c s ≤
      linear203 (fun i => Fintype.card D * w i) 0 t -
        linear203 (fun i => Fintype.card D * w i) 0 s +
          (Fintype.card D * R) * (𝔼 i, (t i - s i)) + Fintype.card D * e := by
  have hm : 0 < normalizer r :=
    mul_pos (mul_pos (Nat.cast_pos.mpr r.many) (batch_pos G)) r.out.mass_pos
  rw [← normalized229 r s t w R e,value228,value228,sub_sub_sub_cancel_right,← sub_div]
  apply div_le_div_of_nonneg_right _ hm.le
  rw [← same229,← same229]
  refine walk229 _ _ sys v hp (fun j : cells229 r D => s j.1) (fun j => t j.1)
    (fun j => hst j.1) ord ha
    (fun i => r.out.mass * ((t i.1 - s i.1) * (w i.1 + R) + e)) ?_
  intro i κ hk Z
  simp only [rowRead229]
  exact h i κ hk Z


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.step229
#print axioms Erdos366.Skeleton.Neutral.raise229
