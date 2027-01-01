import SK1574End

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


open Erdos366.QuotientTerm
open Erdos366.RegisterGate Erdos366.SingleRuns Erdos366.Paths Erdos366.Phases
open Erdos366.GroupOrder
open Global366.GainLink.Packet
open scoped BigOperators NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 20500

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

open Erdos366.Rho Erdos366.SplitDigits Erdos366.BatchGate Erdos366.Columns
open OAI.NumberTheory.Beal.Profile WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Module Finset
open Erdos366.RawPacket

theorem height1588 (D : ℕ) :
    ∀ᶠ G : ℕ in atTop, 0 < G ∧ 40 * D ≤ G ∧ (G:ℝ)^250 ≤ (G:ℝ)^300 / 3^D := by
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (40*D),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((3:ℝ)^D))] with G hg hD h
  refine ⟨hg,hD,(le_div_iff₀ (by positivity)).mpr ?_⟩
  have hG : 1 ≤ (G:ℝ) := by exact_mod_cast hg
  calc
    _ ≤ (G:ℝ)^250 * (G:ℝ)^50 := mul_le_mul_of_nonneg_left
      (h.trans (by simpa only [pow_one] using pow_le_pow_right₀ hG (by decide : 1 ≤ 50))) (by positivity)
    _ = _ := (pow_add (G:ℝ) 250 50).symm

theorem depth1588 (p : Nat.Primes) (N j : ℕ) (hn : 1 ≤ N) :
    ∃ m s : ℕ, j + N - 1 ≤ m ∧ m < s ∧ N ≤ p.val^(s-m) := by
  let m := j + N
  refine ⟨m,m+N,Nat.sub_le _ _,by omega,?_⟩
  rw [Nat.add_sub_cancel_left]
  exact (Nat.lt_two_pow_self (n:=N)).le.trans (Nat.pow_le_pow_left p.property.two_le N)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.height1588
#print axioms Erdos366.Skeleton.Neutral.depth1588
