import SK1550Bound
import SK1549End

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Finset
set_option maxHeartbeats 4800000
omit [IsGalois ℚ E] in
theorem localPivot1550 :
    ∀ᶠ G : ℕ in atTop, ∀ p : ℕ, p.Prime → (G:ℝ)^6 ≤ Real.log p →
    ∀ M : Rows d, boundedEntries M (Real.exp ((G:ℝ)^4)) →
    ∀ (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ) (j : Fin (Count d)), j ∈ pivots (jetSubspace d M 1 g u a) →
    ∃ (D : 𝓞 E) (k : ℕ) (f : Fin k → Fin (Count d)) (w : Fin k → 𝓞 E),
      k ≤ Count d ∧ Function.Injective f ∧ (∀ i, f i < j) ∧ D ≠ 0 ∧
      (∀ (v : PPlace E p) (τ : Gal(E/ℚ)), v.val.abv (τ (D:E)) = 1) ∧
      ∀ c : Alphabet d, ¬active185 d g u a c → D * M j c = ∑ i, w i * M (f i) c := by
  filter_upwards [unit1550 d] with G safe p hp hbig M hM g u a j hj
  obtain ⟨k,hk,f,h,hf,_,hn,early,w,hw⟩ := integral1549 d M g u a j hj
  let B := Matrix.of fun i l => earlier1548 d M g u a j (f i) (h l)
  have bound : boundedEntries B (Real.exp ((G:ℝ)^4)) := by
    intro i l σ
    change ‖σ (earlier1548 d M g u a j (f i) (h l) : E)‖ ≤ _
    unfold earlier1548
    rw [ite_eq_left (early i)]
    exact hM (f i) (h l).val σ
  exact ⟨B.det,k,f,w,hk,hf,early,hn,safe p hp hbig k hk B bound hn,hw⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.localPivot1550
