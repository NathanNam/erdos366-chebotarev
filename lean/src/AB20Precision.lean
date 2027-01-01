import AB20Peak
import AB20Jet

namespace Erdos366.Scalar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val

/-- One set of jet indices for all original pieces, including all
lower depths, chosen without any model or floor. -/
def FitsAt {p' : Nat.Primes} (A : Family p' β) (q : β → ℕ) (H : ℝ) (L d : ℕ) :=
  L < d ∧ ∃ J n : ℕ, 1 ≤ J ∧ 1 ≤ n ∧ J+n-1 ≤ L ∧ (∀ i, q i ≤ J) ∧
    ∀ i D, 0 ≤ D → D ≤ H → Admissible (A.active i) (Rho.top p' n L d) (Cells.depth (A.active i) D)

theorem scalar_precision [Fintype β] {p' : Nat.Primes} (A : Family p' β) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L ≥ L₀, ∃ d₀ : ℕ, L < d₀ ∧ ∀ d ≥ d₀, FitsAt A q H L d := by
  obtain ⟨R,hR,hb⟩ := support_bound A
  let J := Finset.univ.sup q + 1
  obtain ⟨n,hn,hx,hl⟩ := uniform_frame p' (R*H) J {0}
  refine ⟨J+n-1,by unfold J; omega,fun L hL => ?_⟩
  obtain ⟨d₀,hd₀,_,hd,_⟩ := hl L hL
  refine ⟨d₀,hd₀,fun d hh =>
    ⟨hd₀.trans_le hh,J,n,Nat.succ_pos _,hn,hL,
      fun i => (Finset.le_sup (f := q) (Finset.mem_univ i)).trans (Nat.le_succ _),?_⟩⟩
  have hn' : (n:ℝ) ≤ (p'.val:ℝ)^(d-L) := hd.trans
    (pow_le_pow_right₀ (Read366.pgt p').le (Nat.sub_le_sub_right hh L))
  intro i D hD h
  refine ⟨depth_window (A.band i) hD,Eventually.of_forall fun t ht =>
    indicator_of_notMem ht _,Eventually.of_forall fun t ht => ?_⟩
  rw [common_top p' hn',Cells.depth,indicator_of_mem ht]
  have htR : t ≤ R := hb (active_sub A i ht)
  have hR0 := (zero_lt_one.trans (Read366.pgt p')).le.trans hR
  simpa only [zpow_zero,one_mul] using hx 0 (Finset.mem_singleton_self 0) (t * D)
    (mul_le_mul htR h hD hR0)

end
end Erdos366.Scalar
