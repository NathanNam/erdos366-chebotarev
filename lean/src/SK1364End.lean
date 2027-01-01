import SK1363End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 1350000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (M : ScaledModel v κ) (ι₀ : F →+* M.B)

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable (U : ∀ i, Win K (signal1256 Q i)) (L : Type) 
    (S c off : ℝ)


variable {T : Test1162 K} (P : Page1181 T a) (δ₀ : Fin T.m → ℝ)

theorem exact1364 {b : ℝ} (hb : b ≤ a) :
    (shifted1194 P M δ₀ b).cost =
      Asymptotic.const M.U (st (shifted1194 P M δ₀ b).cost) := by
  obtain ⟨x,hx⟩ := taps1363 M.series P.env P.taps
  obtain ⟨y,hy⟩ := windows1363 M P δ₀
  have h := (hx.sup hy).cost
  rw [sup_bot_eq,Read.cost_bot,zero_add,← map_add] at h
  have ht := sub_nonneg.mpr hb
  symm
  apply Asymptotic.const_st_of_nonneg (Read.cost_nonneg _)
    (b:=x + y + P.env.drift (up (a-b)))
  rw [raise1194 P M δ₀ hb, Read.cost_raise _ ht, Read.cost_tap_drift ht, Asymptotic.mk_const,
    map_add (Asymptotic.const M.U) (x+y)]
  exact add_le_add h le_rfl

theorem bill1364 (Δ : ∀ u, Fin (A u).m → ℝ)
    (hd : ∀ u i, Q.r u i = none → Δ u i = 0)
    (hc : ∀ u, c + ((A u).level : ℝ)*S ≤ a) :
    (all1195 Q pp M S c Δ).cost = Asymptotic.const M.U
      ((∑ i, value1162 M (A i) a (Δ i)) + extra1195 pp S c) := by
  rw [← bill1195 Q pp M S c Δ hd hc,pages1195 Q pp M S c Δ hd,Read.pi_cost,
    map_sum,map_sum]
  exact sum_congr rfl fun i _ => exact1364 M (pp i) (Δ i) (hc i)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exact1364
#print axioms Erdos366.Skeleton.Neutral.bill1364
