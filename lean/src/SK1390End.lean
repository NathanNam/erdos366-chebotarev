import SK1390Bound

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


open Finset WindowPrice Profile Gauss ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 9600000
set_option maxRecDepth 78000
variable {K : Type} [Field K] [NumberField K] {φ : InfinitePlace K → (K →+* ℂ)}
    (T : Test1162 K) (Q : Modes1162 T φ)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)

open Asymptotic
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

theorem restored1390 (g : Factor) (H : ℝ) (hH : 0 ≤ H)
    (R : Read L.series (fun _ => env1162 T))
    (h : R ≤ Read.tap (up (H / g.val)) (fun _ => id)) :
    |g.val * st R.cost| ≤ (env1162 T).drift (up H) := by
  have hc := Read.cost_mono h
  rw [Read.cost_tap_drift (div_nonneg hH g.property.le),mk_const] at hc
  have he := const_st_of_nonneg R.cost_nonneg hc
  have h₀ : 0 ≤ st R.cost := (const_nonneg (u := L.U)).mp (R.cost_nonneg.trans he.ge)
  have hu : st R.cost ≤ (env1162 T).drift (up (H / g.val)) :=
    (const_le (u := L.U)).mp (he.le.trans hc)
  have hd : (env1162 T).drift (up (H / g.val)) = g.val⁻¹ * (env1162 T).drift (up H) := by
    simpa only [div_eq_inv_mul,up_mul,zero_smul,add_zero,zero_mul] using
      Costs.drift_mix (env1162 T) g.val⁻¹ 0 (up H) (up H)
  rw [abs_of_nonneg (mul_nonneg g.property.le h₀)]
  rw [hd] at hu
  exact (mul_le_mul_of_nonneg_left hu g.property.le).trans_eq (mul_inv_cancel_left₀ g.property.ne' _)

theorem uniform1390 (v : FinPlace K) (κ : ℝ) (X : List (Exact1162 T))
    (a : ℝ) (δ : Fin T.m → ℝ) :
    ∃ B : ℝ, ∀ (M : ScaledModel v κ) [M.WindowLaws] (g : Factor),
      |reported1162 M T X a δ g| ≤ B := by
  obtain ⟨I,hI⟩ := (env1162 T).typed_exists
  obtain ⟨H,hH,hb,ht,hx,hw⟩ := roof1390 T v κ X a δ I
  refine ⟨(env1162 T).drift (up H),?_⟩
  intro M hM g
  unfold reported1162
  apply restored1390 T M g H hH
  refine sup_le (sup_le (sup_le (Finset.sup_le ?_) (Finset.sup_le ?_))
    (Finset.sup_le ?_)) (Finset.sup_le ?_)
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    refine identity1390 T M hI (fun _ => t.2) ?_
    intro r hr
    rw [temp_smul,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hb t ht r hr) (inv_nonneg.mpr g.property.le)
  · intro p hp
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact mask1390 T M hI t.c (fun _ => t.f) (fun _ => t.typed)
      (max_le (div_nonneg hH g.property.le) (div_le_div_of_nonneg_right (ht t hm) g.property.le))
  · intro p hp
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    let e := fun j (u : Fin t.rank → ℤ) (i : Fin t.rank) => (u i : ZMod (SectorTap.seq M.U j))
    exact mask1390 T M hI t.c (fun j x => e j (t.x x)) (fun j => t.typed.post (e j))
      (max_le (div_nonneg hH g.property.le) (div_le_div_of_nonneg_right (hx t hm) g.property.le))
  · intro i _
    refine ((T.w i).read_le_tap_top M (d:=H/g.val) ?_).trans
      (identity1390 T M hI (fun _ => (T.w i).x) (by simp))
    intro r hr
    have hu := div_le_div_of_nonneg_right
      (hw i _ (((T.band i).mem_scale g.val g.property).mp hr)) g.property.le
    rw [add_div,div_div_eq_mul_div,div_right_comm (_ * g.val) r g.val,
      mul_div_cancel_right₀ _ g.property.ne'] at hu
    exact hu


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.restored1390
#print axioms Erdos366.Skeleton.Neutral.uniform1390
