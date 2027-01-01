import SK223Match
import SK223AtFlag
import SK223FlagLine
import SK199Away
import SK221Unit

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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
theorem finite223 (hT : Wdata x y T) {ρ : ℝ} (hr : 1 < ρ) :
    ∀ᶠ j : ℕ in atTop, ∀ (z : Row E), z ≠ 0 → ∀ v : FinPlace E,
      (boxes221 d T D σ (ρ^j) ρ v).Contains v z →
      Real.log (Gauge.sup v.place z) ≤
        ρ^j / 2 * chargeFlag221 T (.fin v) + total223 D (ρ^j) ρ (.fin v) ∧
      choice223 x y T v z
        ((-(ρ^j)/2 * chargeFlag221 T (.fin v) + ρ^j * lineFlag223 (z 0) (z 1) T (.fin v))
        + part223 x y (z 0) (z 1) D (ρ^j) ρ (.fin v)) := by
  filter_upwards [bandWeight183 D hT hr,away199 d D hr] with j hj ha
  intro z hz v h
  let p := v.resPrime
  let w : PPlace E p.val := ⟨v,rfl⟩
  have hs := pow_pos (zero_lt_one.trans hr) j
  change (atPlace221 d T D σ (ρ^j) ρ p w).Contains v z at h
  rw [part223]
  by_cases hw : (T p w).w ≠ 0
  · have hoff : ¬∃ m, ShortRows.resonant D (ρ^j) ρ p m := fun h' => hw (hj p h' w)
    have h₀ : total223 D (ρ^j) ρ (.fin v) = 0 := by
      rw [total223, scalarCost183, constOff200 _ _ hoff, Nat.cast_zero, zero_mul]
    rw [atPlace221,ite_eq_left hw] at h
    rw [h₀,ite_self,add_zero,add_zero]
    exact flagBound223 T σ hT hs hr p w hw z hz h
  have he := not_not.mp hw
  have hw₁ : chargeFlag221 T (.fin v) = 0 := by
    change (T p w).w * Real.log p.val = 0
    rw [he,zero_mul]
  have hw₂ : lineFlag223 (z 0) (z 1) T (.fin v) = 0 := by
    have hv := applyLineFlag223 (z 0) (z 1) T p w
    rw [he,zero_mul,ite_self] at hv
    exact hv
  rw [hw₁,hw₂,mul_zero,mul_zero,mul_zero,zero_add,zero_add,zero_add]
  by_cases hp : ∃ m, ShortRows.resonant D (ρ^j) ρ p m
  · obtain ⟨m,hm⟩ := hp
    rw [pole_eq221 d T D σ hs hr w he hm] at h
    let g := (frob v)⁻¹ * σ
    let Q := lambda199 d σ g
    have hq : σ * g⁻¹ = frob v := by simp [g]
    have h₁ : Q.a = frob v x := congrArg (fun a : Gal(E/ℚ) => a x) hq
    have h₂ : Q.b = frob v y := congrArg (fun a : Gal(E/ℚ) => a y) hq
    have hd : Q.det = 1 := by
      change (pole221 d D σ p w m).det = 1
      change σ (g.symm x)*σ (g.symm d.form.d) - σ (g.symm y)*σ (g.symm d.form.c) = 1
      rw [← map_mul σ, ← map_mul σ, ← map_sub σ, ← map_mul g.symm, ← map_mul g.symm,
        ← map_sub g.symm,d.form.unimodular,map_one,map_one]
    have hb := local223 v Q ((order221 D m:ℝ) * Real.log p.val) 0
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) hd
      (ha p w m hm (σ*g⁻¹)) z hz h
    have ht : total223 D (ρ^j) ρ (.fin v) = (order221 D m:ℝ)*Real.log p.val := by
      rw [total223,scalarCost183,constOn200 D (order221 D) hs hr hm]
    rw [ht]
    refine ⟨hb.1,?_⟩
    split
    · exact Or.inl hb.1
    · rename_i hneq
      let i : dirs223 x y T := ⟨_,memMark223 x y T (frob v)⟩
      have hne : forms223 x y T i z ≠ 0 := sub_ne_zero.mpr hneq
      have hcross := hb.2
      rw [h₁,h₂] at hcross
      exact Or.inr ⟨i,hne,hcross hne⟩
  rw [atPlace221,ite_eq_right hw,dite_eq_right hp] at h
  have ht : total223 D (ρ^j) ρ (.fin v) = 0 := by
    rw [total223,scalarCost183,constOff200 _ _ hp,Nat.cast_zero,zero_mul]
  rw [ht,ite_self]
  exact ⟨std223 v z hz h,Or.inl (std223 v z hz h)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.finite223
