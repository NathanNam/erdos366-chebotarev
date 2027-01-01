import SK1163Bill
import OAI.NumberTheory.Beal.ProbeCalculus.ReadFresh
import OAI.NumberTheory.Beal.Sensor.Combine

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


open Finset Real LocalModel LocalModel.BoseImpl Seed ProbeCalculus Profile
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 9000000
set_option maxRecDepth 60000
variable {B A : Type} [Field B] [CharZero B] [Field A] [CharZero A] [IsAlgClosed A]
    {p : Nat.Primes} (L : LocalModel B p) (I : Sector) (σ : A →+* B)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World
variable {N : ℕ} (c : Sensor.Curve N)

open ProbeCalculus.Internal.Ctx
variable (u : Fin (N+1) → ∀ k, M.R k)
abbrev vec1163 (N : ℕ) (k : M.ι) := Fin (N+1) → alphabet998 M P₀ k
abbrev env1163 (N : ℕ) (k : M.ι) := Env.pi (fun _ : Fin (N+1) => atom1163 I P₀ M k)

def mix1163 (k : M.ι) (y : vec1163 P₀ M N k) :=
  ∑ j, u j k * val1163 P₀ M ι₀ k (y j)

theorem typeMix1163 : ∀ᶠ k in M.U, (env1163 I P₀ M N k).Typed I (mix1163 P₀ M ι₀ u k) := by
  filter_upwards [typed1163 I P₀ M ι₀] with k h
  intro x y e
  exact sum_congr rfl fun j _ => congrArg (u j k * ·) (h (e j))

theorem mixSum1163 {W : World M.series} (z : W.Val (vec1163 P₀ M N)) :
    (fun k w => mix1163 P₀ M ι₀ u k (z k w)) = ∑ j, sent1163 P₀ M ι₀ u z j := by
  funext k w
  simp [mix1163,sent1163]

theorem capNoise1163 (hc : c.Valid) (hu : ∀ j, M.Val (u j) (c.slope j))
    {W : World M.series} {z : W.Val (vec1163 P₀ M N)}
    (hb : W.Sees (base1163 I P₀ M c) z) :
    W.Has (M.win I .id 0 c.cap) (fun k w => mix1163 P₀ M ι₀ u k (z k w)) := by
  rw [mixSum1163 P₀ M ι₀ u (W:=W) z]
  refine has_sum fun j _ => ?_
  have hx := sees_bot.mp ((sees_raise (hc.level j)).mp (sees_pi.mp hb j))
  have ht := hx.zero.map (val1163 P₀ M ι₀)
  rw [shift_at,sub_neg_eq_add,zero_add] at ht
  have hty := (assigns_pi.mp hb.assigns j).typed (typed1163 I P₀ M ι₀)
  apply (has_piece_iff (c:=Cut.full I) (hty.map (fun k z => u j k * z))).mp
  exact has_mul_auto hc.radial_cap (hc.level j) (hu j) hty ht (fun r _ => c.listen_cap r j)

def alone1163 :=
  base1163 I P₀ M c ⊔ (M.win I .id 0 c.full).read (mix1163 P₀ M ι₀ u)

theorem actualNoise1163 (hp : v.resPrime ∈ P₀) (hc : c.Valid)
    (ht : ∀ j, c.level j < c.H) (hu : ∀ j, M.Val (u j) (c.slope j)) :
    (base1163 I P₀ M c).cost + toll M I c.resid ≤ (alone1163 I P₀ M ι₀ c u).cost := by
  apply noiseLower1163 I P₀ M ι₀ c u hp hc ht hu _ le_sup_left
  intro W z hz
  rw [← mixSum1163 P₀ M ι₀ u (W:=W) z]
  exact ((sees_read (typeMix1163 I P₀ M ι₀ u)).mp (sees_sup.mp hz).2).2


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.vec1163
#print axioms Erdos366.Skeleton.Neutral.env1163
#print axioms Erdos366.Skeleton.Neutral.mix1163
#print axioms Erdos366.Skeleton.Neutral.typeMix1163
#print axioms Erdos366.Skeleton.Neutral.mixSum1163
#print axioms Erdos366.Skeleton.Neutral.capNoise1163
#print axioms Erdos366.Skeleton.Neutral.alone1163
#print axioms Erdos366.Skeleton.Neutral.actualNoise1163
