import CA77Leaf
namespace Erdos366.CoordinateGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
open Erdos366.Frob Erdos366.Tile Erdos366.Raise

open Erdos366.First Erdos366.Product Erdos366.Scale
open scoped NumberField


open Erdos366.DriftGate Erdos366.Gate
open Erdos366.QuotientTerm Erdos366.RingGate Erdos366.Fork107
variable {Z : ScaledModel v κ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {ι : E →+* ℂ_[v.resPrime]} {σ : E ≃ₐ[ℚ] E} {n L m J d : ℕ}

variable {β : Type}

/-- Propagate a common leaf top through all realized products. The target
height is specified at the current root. Each descent multiplies it by
three, so shorter paths consume less of the available height. -/
theorem tree_jets {I : Sector} {t : Tree β Unit} {w : β → ℕ} {S : β → Set ℝ}
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hL : J+n-1 ≤ L) (hm : L < m)
    {hd : 0 < d} {δ : ModO E (p^L)} [Finite (Extension d δ)]
    {Ω : World Z.series} {x : β → Ω.Val (fun _ => Extension d δ)}
    {z : Ω.Val (fun _ => Extension d δ)} {a b H U : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hH : 0 ≤ H)
    (height : H*3^depth t ≤ U) (bound : b*U ≤ top v.resPrime n L m)
    (ord : Ordered I t) (count : total w t ≤ J) (inc : Included w S t a b)
    (inp : Leaves (fun B i => Input Z ι σ hd δ Ω B (w i) n m U (S i) (x i)) t)
    (run : Realizes Ω I (fun _ _ => AddMonoidHom.mul) x t z) :
    JetsAt Z ι σ hd δ Ω (rootSector t) (total w t) m (rise 0 H (Icc a b)) z := by
  induction t generalizing a b H z with
  | leaf B i =>
    change z = x i at run
    subst z
    have hU : H ≤ U := by simpa only [depth,pow_zero,mul_one] using height
    refine restrict_input hκ hJ hn count hL hm ha hH hU
      ((mul_le_mul_of_nonneg_left hU (ha.le.trans hab)).trans bound) ?_ inp
    intro pos y hy
    simpa only [one_mul] using inc i pos 1 ⟨rfl,rfl⟩ y hy
  | node F e l r il ir =>
    obtain ⟨u,other,lu,rv,fr⟩ := run
    obtain ⟨fle,share,ol,orr⟩ := ord
    obtain ⟨⟨al,abl,bl,li⟩,⟨ar,abr,br,ri⟩⟩ := both_bands ha hab share inc
    rw [depth,pow_succ,← mul_assoc,mul_right_comm] at height
    have hp := mul_nonneg hH (by norm_num : (0:ℝ) ≤ 3)
    have cut (c : ℕ) (hc : c ≤ max (depth l) (depth r)) :
        H*3 * 3^c ≤ U :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hc) hp).trans height
    have up : H*3 ≤ U := by simpa using cut 0 (Nat.zero_le _)
    have lift {b' : ℝ} (h : b' ≤ b) : b'*U ≤ top v.resPrime n L m :=
      (mul_le_mul_of_nonneg_right h (hp.trans up)).trans bound
    rw [total] at count
    have left := il al abl hp (cut _ (le_max_left ..)) (lift bl) ol
      (Nat.le_trans (Nat.le_add_right ..) count) li inp.1 lu
    have right := ir ar abr hp (cut _ (le_max_right ..)) (lift br) orr
      (Nat.le_trans (Nat.le_add_left ..) count) ri inp.2 rv
    have parent := all_coordinates (C := ⟨I,F,fle⟩) hκ hJ hn count hL hm
      (inside ol) (inside orr) share ha hab hp
      ((mul_le_mul_of_nonneg_left up (ha.le.trans hab)).trans bound) left right fr
    rw [mul_div_cancel_right₀ H (by norm_num : (3:ℝ) ≠ 0)] at parent
    exact parent

end
end Erdos366.CoordinateGate
