import SK393End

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


open Finset
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
set_option maxHeartbeats 6200000

variable {A : Type} [CommRing A] (φ : A →+* K)
  {N : ℕ} (n : ℕ) (D : A) (c C H B : Fin N → A)
  (a b e f : Fin (N+1) → A) (r s : Fin (N+1) → Aˣ) (t : Fin N → Aˣ)
include hv
local notation "Y" => seq381 n D c C H B a b e f r s t

theorem seq394
    (ha : v (φ (normal381 (r (Fin.last N)) 1 (a (Fin.last N)))) ≤ 1)
    (hb : v (φ (normal381 (s (Fin.last N)) 1 (b (Fin.last N)))) ≤ 1)
    (h : ∀ i : Fin N,
      guard393 v (φ D)
        (φ (normal381 (r i.castSucc) (t i) (e i.succ*↑(r i.succ))))
        (φ (normal381 (s i.castSucc) (t i) (f i.succ*↑(s i.succ)))) ∧
      v (φ (c i)) ≤ 1 ∧ v (φ (C i)) ≤ 1 ∧ v (φ (t i)) ≤ 1 ∧
      v (φ (normal381 (r i.castSucc) (t i) (a i.castSucc))) ≤ 1 ∧ v (φ (H i)) ≤ 1 ∧
      v (φ (normal381 (s i.castSucc) (t i) (b i.castSucc))) ≤ 1 ∧ v (φ (B i)) ≤ 1)
    (j : Fin (N+1)) : safe393 v (map337 φ (Y j)) := by
  induction j using Fin.reverseInduction with
  | last =>
    unfold seq381
    rw [Fin.reverseInduction_last]
    exact ⟨by simp [map337],ha,hb⟩
  | cast i ih =>
    obtain ⟨hg,hc,hC,ht,hu,hH,hw,hB⟩ := h i
    unfold seq381
    rw [Fin.reverseInduction_castSucc,layer381,commute337]
    exact step393 v hv ih hg hc hC ht hu hH hw hB n

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.seq394
