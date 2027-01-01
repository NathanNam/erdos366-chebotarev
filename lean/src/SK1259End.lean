import SK1258End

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
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (M : ScaledModel v κ) (ι₀ : F →+* M.B)

def raise1259 (κ δ : ℝ) (θ : Option (InfinitePlace K)) (u : Fin n)
    (j : Fin (A u).m) : ℝ :=
  match Q.r u j with
  | none => 0
  | some B => δ + match θ with
    | none => 0
    | some z => κ * B z

def bump1259 (κ : ℝ) (θ : Option (InfinitePlace K)) (i : Ordinary1178 Q) :=
  raise1259 Q κ 0 θ i.1.1 i.1.2

theorem classify1259 (κ δ : ℝ) (θ : Option (InfinitePlace K)) (i : Ordinary1178 Q) :
    tilt1257 Q (raise1259 Q κ δ θ) i =
      if mode1178 Q i then 0 else δ + bump1259 Q κ θ i := by
  cases he : Q.r i.1.1 i.1.2 <;> simp [mode1178,tilt1257,bump1259,raise1259,he]

theorem avoid1259 (κ : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioo (0:ℝ) 1 ∧
    ∀ (θ : Option (InfinitePlace K)) (i : Ordinary1178 Q),
      tilt1257 Q (raise1259 Q κ δ θ) i = 0 ↔ mode1178 Q i = true := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ θ i, δ + bump1259 Q κ θ i ≠ 0 := by
    refine eventually_all.mpr fun θ => eventually_all.mpr fun i => ?_
    by_cases hz : bump1259 Q κ θ i = 0
    · filter_upwards [self_mem_nhdsWithin] with d hd
      simpa [hz] using (show 0 < d from hd).ne'
    have h₁ : 0 ≠ -bump1259 Q κ θ i := by simp [hz]
    filter_upwards [eventually_ne_nhds h₁ |>.filter_mono nhdsWithin_le_nhds] with d hd
    exact fun eq => hd (eq_neg_of_add_eq_zero_left eq)
  filter_upwards [h,Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with δ hd hl
  refine ⟨hl,fun θ i => ?_⟩
  rw [classify1259]
  by_cases hi : mode1178 Q i = true <;> simp [hi,hd θ i]

theorem clearing1259 (V : Finset (FinPlace K))
    (hv : ∀ u j z v, 1 < (v : FinPlace K).abv (arg1162 (A u) j z) → v ∈ V) :
    ∃ U : ∀ i, Win K (signal1256 Q i),
      (∀ i, (U i).cut = (given1256 Q i).cut) ∧
      (∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z) ∧
      (∀ i v, v ∉ V → (v : FinPlace K).abv ((U i).d:K) = 1) ∧
      (∀ i, (U i).tau = 0) ∧
      (∀ i, mode1178 Q i = true → (U i).d = 1 ∧ (U i).cut.J = (U i).cut.I) := by
  choose U hc hx hs ht hi using fun i : Ordinary1178 Q =>
    normalized1169 (given1256 Q i) V (hv i.1.1 i.1.2)
  refine ⟨U,hc,hx,hs,ht,fun i h => ⟨hi i (active1178 Q i h).2,?_⟩⟩
  rw [hc]
  exact (active1178 Q i h).1

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raise1259
#print axioms Erdos366.Skeleton.Neutral.bump1259
#print axioms Erdos366.Skeleton.Neutral.classify1259
#print axioms Erdos366.Skeleton.Neutral.avoid1259
#print axioms Erdos366.Skeleton.Neutral.clearing1259
