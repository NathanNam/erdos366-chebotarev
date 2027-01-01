import SK211Low
import SK211Pole
import SK211Prices
import SK211Emit
import SK211Approx
import SK202Late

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


open WindowPrice Profile Spectral NeutralSubstitution ShortRows

/-- At a resonant prime, read the whole cleared window through the
scaled plain test. There is one late threshold for all sheets. -/
theorem resonances211 (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G)
    (l : ℕ) (hb : inputs d b) (hc : markerClause d a)
    (hh : ∀ (α : Fin a.A) (h : Option S) (z : ℝ), 0 ≤ z →
      let a0 := z*(a.floor α + t h)
      let H := a0 + z
      0 ≤ a0 ∧ H ≤ z*(G:ℝ)^300/jetLoss d ∧ H ≤ z*(a.floor α + U) ∧
        ∀ k, d.form.priority k < d.form.priority h → H ≤ z*(a.floor α + t k)) :
    resonant202 d b t U a l := by
  intro η _
  refine ⟨1,one_pos,fun δ hδ _ => ⟨priceK211 d,(priceKPos211 d).le,fun m => ?_⟩⟩
  have hρ := Real.one_lt_exp_iff.mpr hδ
  have hd : (discr E : E) ≠ 0 := by exact_mod_cast discr_ne_zero E
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((lateClear211 d b hb.2.2.2.1 hρ).and
    (lateUnit211 d.mesh hρ hd))
  refine ⟨K,?_⟩
  rintro k R hk hR v _ ⟨α,r,σ,i,h,y⟩ ⟨m',hm⟩ Z
  let j := k (h,σ) i
  let D := logBand hδ (δ*j)
  let z := damp202 (priceK211 d) v.resPrime
  let g := (frob v)⁻¹ * σ
  let u := (d.mesh.z m' + d.mesh.z (m'+1))/2
  let q := orders d h g u
  let v' : PPlace E v.resPrime.val := ⟨v,rfl⟩
  obtain ⟨hf,hv⟩ := hK j (hk (h,σ) i)
  obtain ⟨hz,hu,_,hlo,hhi,hcost,hbound⟩ := prices211 d hδ j v.resPrime hm
  obtain ⟨ha,hle,hU,hg⟩ := hh α h z hz.le
  have hH := add_nonneg ha hz.le
  have hmid : u ∈ Set.Ico (d.mesh.z m') (d.mesh.z (m'+1)) := by
    have hlt := d.mesh.increasing hm.1.le hm.1 (Nat.lt_succ_self m')
    exact ⟨by unfold u;linarith only [hlt], by unfold u;linarith only [hlt]⟩
  obtain ⟨e,c,he,hzero,hc',hr⟩ := sheet211 d b h σ η (Real.exp δ) j (R h σ i)
    v.resPrime v' (hR h σ i) y hm
  refine Read.le_iff.mpr fun W x hx => ?_
  let X : Idx n h → W.Val (fun _ => 𝓞 E) :=
    fun k j ω => σ • signalY184 d a (α,r,column n h k) (x j ω)
  have ht (k : Idx n h) : W.HasTapMod (.full a.out) (z*(a.floor α+t h)) 0 (X k) := by
    have ht' := (plainTaps211 d b t U a l Z z hx).2 α r (column n h k)
    rw [blockColumn211] at ht'
    exact tapped_conj σ ht'
  rw [Test.read_win,Win.sees_read]
  refine ⟨hx.assigns,poles211 (Z := Z) (W := W) (D.scale a.κ₀ a.pos) (R h σ i) y X q
    (fun k j => σ (d.rows.finalRows g u (column n h k) (column n h j)))
    ht e c he hzero hc' hr ?_⟩
  intro k hq
  obtain ⟨M,f,hM,heq⟩ := hf σ g ⟨m',hm.1⟩ (column n h k) hq v.resPrime v' hm
  let B := fun c => ∑ i, f i * b.rows (.inl i.val) c
  let H := z*(a.floor α+t h)+z
  obtain ⟨N,prec,root,hN,hp,_,hs,hceil⟩ := ceiling211 v.resPrime (Fintype.card L) 0
    (max (d.mesh.z d.mesh.N * (z*(G:ℝ)^300/jetLoss d))
      (D.hi*(z*(a.floor α+t h))+(q k:ℝ)*Real.log v.resPrime.val))
  obtain ⟨htop,hcap⟩ := max_le_iff.mp hceil
  have hend := (mul_le_mul (d.mesh.increasing.monotoneOn
    (show m'+1 ≤ d.mesh.N from hm.1) (le_refl d.mesh.N) hm.1) hle hH (bandPos183 d.mesh le_rfl).le).trans htop
  have hqL : q k ≤ Fintype.card L := hbound g (column n h k)
  have hp' : q k+N-1 ≤ prec := by omega
  have hlow := low211 d b t U a l v Z W x z H hc hz hH hle hx α r h k hU hg g m' N
    prec root hm.1 u hmid hq hN hp hs htop M f heq
  exact pole211 d b t U a l v Z z hx α r h σ D k u M B hM heq (e := z) (q := q k)
    (N := N) (prec := prec) (root := root) (hv v.resPrime v' m' hm)
    hq hN hp' hs ha hz.le hu hlo hhi (hcost _ hqL) hcap hend hlow

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.resonances211
