import SK245Level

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
variable {C : Type} [Fintype C] [Nonempty C] (r : Readings E C G)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
  (v : FinPlace E)

omit [IsGalois ℚ E] in
/-- A whole sweep only pays the range of the depths times the excess
rate. There is no charge proportional to the absolute base width. -/
theorem shortStep245 (hp : (prior228 r pr l).Pure)
    (o : cells229 r C ≃ Fin (Fintype.card (cells229 r C)))
    (s t w : Fin r.A × C → ℝ) {H R : ℝ} (hR : 0 ≤ R) (e c : ℝ)
    (hst : s ≤ t) (hu : ∀ i, t i - s i ≤ 2*H)
    (ha : Antitone (fun k => t (o.symm k).1))
    (hs : step229 r (1 : Matrix C C (𝓞 E)) pr l v o s t w R e) :
    let f := value228 r sys pr l (1 : Matrix C C (𝓞 E)) c
    let F := linear203 (price245 r w) 0
    f t - F t ≤ f s - F s + Fintype.card C * (2*H*R + e) := by
  intro f F
  have : Nonempty (Fin r.A) := ⟨⟨0,r.many⟩⟩
  have hb : (𝔼 i, (t i - s i)) ≤ 2*H := by
    rw [← Fintype.expect_const (ι := Fin r.A × C) (2*H)]
    exact Finset.expect_le_expect fun i _ => hu i
  have h := raise229 r (1 : Matrix C C (𝓞 E)) pr l sys v hp o s t w R e c hst ha hs
  change f t - f s ≤ F t - F s + ((Fintype.card C:ℝ)*R)*(𝔼 i, (t i - s i)) +
    Fintype.card C*e at h
  linarith only [h,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (Fintype.card C:ℝ)*R)]

omit [IsGalois ℚ E] in
omit [Nonempty C] in
theorem nearby245 (H X : ℝ) (hw : ∀ i, |r.floor i-X| ≤ H) (u : ℝ) :
    let d := depth245 r u
    (fun _ => X+u-H) ≤ d ∧ (∀ i, d i - (X+u-H) ≤ 2*H) ∧
    d ≤ (fun _ => X+u+H) ∧ (∀ i, (X+u+H) - d i ≤ 2*H) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> intro i <;> obtain ⟨a,b⟩ := abs_le.mp (hw i.1) <;>
    simp only [depth245] <;> linarith only [a,b]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shortStep245
#print axioms Erdos366.Skeleton.Neutral.nearby245
