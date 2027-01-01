import SK1160Install
import SK1159Ordinary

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


open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
variable {B K : Type} [Field B] [CharZero B] [Field K] {p : Nat.Primes} {Ω : Type}
    (U : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℕ) (hb : ∀ j, 0 < b j)
    (hr : Rate U L (fun j => (b j:ℝ)))
    {X : Ω → Type} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (hsize : ∀ j, (b j)^2 ≤ Nat.card (X j))
    {J : Type} [Fintype J] {ι : J → Type} [∀ i, Fintype (ι i)]
    (R : ∀ j, Rig K (X j) ι)
    {Λ : Type} {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (r : ∀ j a, D a → Fin (N a+1) → X j → K)
    (hu : ∀ j a i k x, IsIntegral ℤ (r j a i k x))
    (Q : Arena K B) (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ)
    (m : (Σ a, D a) → ℝ) (α : ℝ)
    (q : ∀ i, ι i → ℝ) (I : J → Sector) (l : J → ℝ)
    {S ε : ℝ}
set_option maxHeartbeats 6600000
set_option maxRecDepth 90000

include hr in
theorem ordinary1170 (hS : 1 < S) (hl : ∀ i, 0 < l i)
    (hi : ∀ i, 0 < (I i).mass) (he : 0 < ε)
    (hq : ∀ i k, S^2*l i ≤ q i k)
    (ok : ∀ᶠ j in U, Q.Generic (L j).toPriceAt ∧ (R j).Typed I ∧
      ∀ i, (R j).top i = S^2 ∧ ∀ k, (R j).tap.Has (up (-S)) ((R j).coeff i k)) :
    let mass := fun i => (I i).mass / l i
    let T := fun j => cut1158 (R j) (b j) (hb j) (hsize j)
    let trial := fun j => joint1106 N (T j) (r j) (last999 (b j)) (S^2) (hu j)
    let y := fun j δ => original1158 q mass (α+1/2) (b j) δ (X j)
    let load := fun j δ => load1107 N (last999 (b j)) freq t S (b j) (y j δ) m α 0
    let price := fun δ => Asymptotic.mk U (fun j =>
      (trial j).price Q (L j).toPriceAt (load j δ))
    price 0 - price ε ≤ const U (ε * ∑ i, cost1082 1 (mass i) (α+1/2) S) := by
  intro mass T trial y load price
  let c := fun j => frozen1159 (R j) (b j) N (r j) Q (L j).toPriceAt freq t S m α q
  let z := fun j => signal1159 (R j) (b j) N Q freq t S m α q
  let cost := fun g : Ω → J → ℕ → ℝ => Asymptotic.mk U (fun j =>
    (short1088 (L j) (c j) (z j) (S^2) (g j) (last999 (b j))).cost (R j).env)
  have eq (δ : ℝ) : price δ = cost (fun j => charges mass (α+1/2) (b j) δ) := by
    apply Asymptotic.mk_congr
    filter_upwards [ok] with j hj
    exact convert1159 (R j) (b j) (hb j) (hsize j) N (r j) (hu j) Q (L j).toPriceAt
      freq t S m α q hj.1 (fun i => (hj.2.2 i).1) _ (fun _ => charges_zero ..)
  have hz : price 0 = cost 0 := by
    rw [eq]
    congr 1
    funext j i k
    simp [charges]
  rw [hz,eq ε]
  have hp : 0 < S := zero_lt_one.trans hS
  refine cutLoss1090 U L (fun j => (b j:ℝ)) (fun j => Nat.cast_pos.mpr (hb j)) hr
    (fun j => (R j).env) c I z (fun _ => 1) (fun _ => 0) l (fun _ => 0)
    (α+1/2) (C:=0) (R:=1) (S:=S) le_rfl zero_le_one (fun _ => by simp)
    (by simpa using hS) (fun _ => by simp) hl hi he ?_
  filter_upwards [ok] with j hj
  refine ⟨(Body.sep_view (R j).separates).add_right _,?_⟩
  intro i
  refine ⟨(R j).signal_typed hj.2.1 _ _ i,?_,?_⟩
  · rw [sub_zero]
    exact score1159 (R j) (b j) N Q (L j).toPriceAt freq t S m α q hj.1 i (l i) (hq i)
  · rw [show shift1081 0 S 1 0 = S by simp [shift1081,hp.le]]
    exact free1159 (R j) (b j) N (r j) Q (L j).toPriceAt freq t S m α q i (hj.2.2 i).2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ordinary1170
