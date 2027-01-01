import SK1616End
import SK228Invert
import SK187Mix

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
open scoped NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 970000
set_option maxRecDepth 11500
variable {C D : Type} [Fintype C] [Fintype D] {N : ℕ}
  (r : Readings E (C ⊕ D) G)
  (R : Matrix (Fin N) (Fin N) (𝓞 E))
  (U : Matrix (Fin N) D (𝓞 E)) (M : Matrix (Fin N) C (𝓞 E))
  (H : ℝ) (h : Fin N → ℝ)

theorem midpoint1620 (hm : Function.Injective M.mulVec) (hr : ∀ i j, i < j → R i j = 0)
    (hn : ∀ i, R i i ≠ 0) {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) :
    (extension r (common1616 R U M) (fun _ => H/2)).read Z =
      (extension r (1 : Matrix (C ⊕ D) (C ⊕ D) (𝓞 E)) (fun _ => H/2)).read Z := by
  have hi : Function.Injective (1 : Matrix (C ⊕ D) (C ⊕ D) (𝓞 E)).mulVec := by
    intro x y e
    simpa only [Matrix.one_mulVec] using e
  refine Read.ext fun W u _ => ?_
  rw [seesUniform228 r _ (injective1616 R U M hm hr hn), seesUniform228 r _ hi]

theorem mixed1620 (hm : Function.Injective M.mulVec) (hr : ∀ i j, i < j → R i j = 0)
    (hn : ∀ i, R i i ≠ 0)
    {v : FinPlace E} {κ : ℝ} {Q : TestPrice E} (hq : Q.At v κ)
    (B X Y Z : Test E r.env) (ha : Test.Mix (1-1/2) (1/2) X Y Z) :
    let A := common1616 R U M
    let F := B + extension r A (Sum.elim h (fun _ : D => H))
    let P := B + extension r A (Sum.elim (fun i => H-h i) (fun _ : D => 0))
    Q.cost (F+X) ≤ Q.cost F → Q.cost (P+Y) ≤ Q.cost P →
      2 * Q.cost (B + extension r (1 : Matrix (C ⊕ D) (C ⊕ D) (𝓞 E))
        (fun _ => H/2) + Z) ≤ Q.cost F + Q.cost P := by
  intro A F P hf hp
  let f := Sum.elim h (fun _ : D => H)
  let p := Sum.elim (fun i => H-h i) (fun _ : D => 0)
  have ht : (fun j => (1-1/2)*f j + (1/2)*p j) = fun _ => H/2 := by
    funext j
    cases j <;> simp only [f,p,Sum.elim_inl,Sum.elim_inr] <;> ring
  have hi := extensionMix187 r A f p (1/2)
  rw [ht] at hi
  have hx := hq.mix (by constructor <;> norm_num)
    (((Test.Mix.refl B (1/2)).add hi).add ha)
  have he : Q.cost (B + extension r A (fun _ => H/2) + Z) =
      Q.cost (B + extension r (1 : Matrix (C ⊕ D) (C ⊕ D) (𝓞 E)) (fun _ => H/2) + Z) := by
    apply hq.cost_congr
    intro L
    simp only [Test.read_add,A,midpoint1620 r R U M H hm hr hn L]
  change Q.cost (B + extension r A (fun _ => H/2) + Z) ≤
    (1-1/2)*Q.cost (F+X) + (1/2)*Q.cost (P+Y) at hx
  rw [← he]
  linarith only [hx,hf,hp]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.midpoint1620
#print axioms Erdos366.Skeleton.Neutral.mixed1620
