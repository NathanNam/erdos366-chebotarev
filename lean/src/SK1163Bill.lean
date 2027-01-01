import SK1163Recover
import SK1163Extra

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

variable (u : Fin (N+1) → ∀ k, M.R k)
    {W : World M.series} (z : W.Val (fun k => Fin (N+1) → alphabet998 M P₀ k))

def sent1163 (j : Fin (N+1)) : W.Val M.R :=
  fun k w => u j k * val1163 P₀ M ι₀ k (z k w j)

theorem hear1163 (hc : c.Valid) (hu : ∀ j, M.Val (u j) (c.slope j))
    {f : Fin (N+1) → ℝ → ℝ} (hf : ∀ j, Radial 0 (f j))
    (hb : W.Sees (base1163 I P₀ M c) z) :
    W.Sees (channels1163 I P₀ M ι₀ c f) z ↔
    ∀ j, W.Has (M.win I .id 0 (f j)) (sent1163 P₀ M ι₀ u z j) := by
  rw [channels1163, sees_pi]
  refine forall_congr' fun j => ?_
  have hx := sees_bot.mp ((sees_raise (hc.level j)).mp (sees_pi.mp hb j))
  have ht := hx.zero.map (val1163 P₀ M ι₀)
  rw [shift_at,sub_neg_eq_add,zero_add] at ht
  have hty := (assigns_pi.mp hb.assigns j).typed (typed1163 I P₀ M ι₀)
  rw [sees_raise (hc.level j),sees_read (typed1163 I P₀ M ι₀), and_iff_right hx]
  exact (pull1163 I M (hf j) (hc.level j) (hu j) hty ht).symm

/-- Spectral 3752–3775. Any reading on the noise product carrying
its taps and g on the mixed sum costs at least the taps plus I_b
in the final ordered space. No outside estimates for the cost of the
individual letters or their mixture occur among the hypotheses. -/
theorem noiseLower1163 (hp : v.resPrime ∈ P₀) (hc : c.Valid)
    (ht : ∀ j, c.level j < c.H) (hu : ∀ j, M.Val (u j) (c.slope j))
    (R : Read M.series (fun k => Env.pi (fun _ : Fin (N+1) => atom1163 I P₀ M k)))
    (hb : base1163 I P₀ M c ≤ R)
    (hs : ∀ (W : World M.series) (z : W.Val (fun k => Fin (N+1) → alphabet998 M P₀ k)),
      W.Sees R z → W.Has (M.win I .id 0 c.full) (∑ j, sent1163 P₀ M ι₀ u z j)) :
    (base1163 I P₀ M c).cost + toll M I c.resid ≤ R.cost := by
  have hre : channels1163 I P₀ M ι₀ c (fun _ => c.full) ≤
      R ⊔ channels1163 I P₀ M ι₀ c c.comp := by
    refine Read.le_iff.mpr fun W z hz => ?_
    obtain ⟨h₁,h₂⟩ := sees_sup.mp hz
    have h₀ := Read.le_iff.mp hb W z h₁
    apply (hear1163 I P₀ M ι₀ c u z hc hu (fun _ => hc.radial_full) h₀).mpr
    exact recover1163 I M c hc _ (hs W z h₁)
      ((hear1163 I P₀ M ι₀ c u z hc hu hc.radial_comp h₀).mp h₂)
  have h := (((extra1163 I P₀ M ι₀ c hc).sup_left R).mono hre (sup_le le_rfl hb)).cost
  rw [separate1163 I P₀ M ι₀ c hp hc ht] at h
  rw [← toll_savings M I hc, sum_sub_distrib,← add_sub_assoc, sub_le_iff_le_add]
  exact h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sent1163
#print axioms Erdos366.Skeleton.Neutral.hear1163
#print axioms Erdos366.Skeleton.Neutral.noiseLower1163
