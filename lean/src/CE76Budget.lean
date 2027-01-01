import CD76Final
namespace Erdos366.OmitGate
open Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.RawPacket Erdos366.LeafScale Erdos366.ShadowAngles Erdos366.ShadowGate
open Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.FiniteShadow Erdos366.MomentProof
open Erdos366.BillGate
set_option maxRecDepth 7000
variable {α : Type} {u : Ultrafilter α} {m n G : ℕ} {S C : ℝ}

/-- Two bounds against a common price, regardless of the two contexts. -/
theorem join_bounds {x y r : Asymptotic u}
    (hx : |x-r| ≤ Asymptotic.const u ((m:ℝ)*S*(G:ℝ)^(-C)))
    (hy : |y-r| ≤ Asymptotic.const u ((n:ℝ)*S*(G:ℝ)^(-C))) :
    |x-y| ≤ Asymptotic.const u (((m:ℝ)+n)*S*(G:ℝ)^(-C)) := by
  have h := abs_sub_le x r y
  rw [abs_sub_comm r y] at h
  refine (h.trans (add_le_add hx hy)).trans_eq ?_
  rw [← map_add]
  congr 1
  ring

/-- Losing one power absorbs the cost of two installations when the
larger count is at most twice the smaller one. -/
theorem absorb (hg : 4 ≤ Real.log G) (hm : m ≤ 2*n) (hs : 0 ≤ S) :
    ((m:ℝ)+n)*S*(G:ℝ)^(-(C+1)) ≤ (n:ℝ)*S*(G:ℝ)^(-C) := by
  have gp : 0 < (G:ℝ) := by
    by_contra! h
    have e := le_antisymm h (Nat.cast_nonneg _)
    rw [e,Real.log_zero] at hg
    norm_num at hg
  have g3 : 3 ≤ (G:ℝ) := by linarith [Real.log_le_sub_one_of_pos gp]
  have mn : (m:ℝ) + n ≤ (n:ℝ) * G := by
    have hm' : (m:ℝ) ≤ 2*n := by exact_mod_cast hm
    nlinarith [mul_le_mul_of_nonneg_left g3 (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  calc
    _ ≤ ((n:ℝ)*G)*S*(G:ℝ)^(-(C+1)) := by gcongr
    _ = (n:ℝ)*S*((G:ℝ)^(-(C+1)) * (G:ℝ)^((1:ℝ))) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add gp,show -(C+1)+1 = -C by ring,mul_assoc]

end
end Erdos366.OmitGate
