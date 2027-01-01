import SK410Slot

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
variable {N : ℕ} {A : Type} [CommRing A]
    (n : ℕ) (D : A) (c C H B : Fin N → A)
    (a b e f : Fin (N+1) → A) (r s : Fin (N+1) → Aˣ) (t : Fin N → Aˣ)
set_option maxHeartbeats 8500000
local notation "Y" => seq381 n D c C H B a b e f r s t
variable {L : Type} [Field L] (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v)
  (φ : A →+* L) {R : ℝ}
local notation "X₀" => join407 n D c C H B a b e f r s t
local notation "J₀" => multiplier407 n D c C H B a b e f r s t
local notation "G₀" => residue407 n D c C H B a b e f r s t

include hv in
theorem all410 (hR : 1 ≤ R) (hc : ∀ i, v (φ (c i)) ≤ R) (hC : ∀ i, v (φ (C i)) ≤ R)
    (hp : ∀ i, v (φ (edge410 e r t i))*R < 1) (hq : ∀ i, v (φ (edge410 f s t i))*R < 1)
    (hd : ∀ i, v ((1-φ D)*φ (edge410 e r t i))*R < 1) :
    (∀ j, v (φ (Y j).x) ≤ R) ∧
    ∀ i, v (φ (J₀ i)) = 1 ∧ v (φ (G₀ i)) ≤ v (1-φ D) * v (φ (X₀ i)) ∧
      v (φ (G₀ i))*R < 1 := by
  have hu (i : Fin N) := slot410 n D c C H B a b e f r s t v hv φ i hR
    (hc i) (hC i) (hp i) (hq i) (hd i)
  have hs (j : Fin (N+1)) : v (φ (Y j).x) ≤ R := by
    induction j using Fin.reverseInduction with
    | last =>
      rw [(last381 n D c C H B a b e f r s t).1,map_zero,map_zero]
      exact zero_le_one.trans hR
    | cast i hi => exact (hu i hi).1
  exact ⟨hs,fun i => (hu i (hs i.succ)).2⟩

theorem products410 (J : Fin N → A) (hj : ∀ i, v (φ (J i)) = 1) (j : Fin (N+1)) :
    v (φ (prod333 (rotated407 e J) j)) = v (φ (prod333 e j)) ∧
    v (φ (prefix407 e J j)) = v (φ (prod333 e j)) := by
  have h (k : Fin (N+1)) : v (φ (rotated407 e J k)) = v (φ (e k)) := by
    induction k using Fin.cases with
    | zero => simp [rotated407]
    | succ i => rw [rotated407,Fin.cases_succ,map_mul,map_mul,hj,mul_one]
  have he : v (φ (prod333 (rotated407 e J) j)) = v (φ (prod333 e j)) := by
    unfold prod333
    rw [map_prod,map_prod,map_prod,map_prod]
    exact prod_congr rfl fun k _ => h k
  have hf : v (φ (Fin.lastCases (motive:=fun _ => A) 1 J j)) = 1 := by
    cases j using Fin.lastCases with
    | last => simp
    | cast i => rw [Fin.lastCases_castSucc,hj]
  exact ⟨he,by rw [prefix407,map_mul,map_mul,hf,mul_one,he]⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.all410
#print axioms Erdos366.Skeleton.Neutral.products410
