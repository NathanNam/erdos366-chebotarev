import SK1162Perturb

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


open Finset Real Sensor Profile Asymptotic ScaledModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 28000000
set_option maxRecDepth 94000

/-- Unpack the explicit uniform excess in perturbed1050 without changing
the background. The unmodified slices are admissible with free summand 0. -/
theorem proof56 : spectral56 := by
  intro N D iD nD l R α c C hi hr ha hc hC horder hl
  obtain ⟨i₀,_,hmin⟩ := Finset.exists_min_image Finset.univ (l 0) Finset.univ_nonempty
  let r₀ := l 0 i₀ / 3
  have h₀ : 0 < r₀ := div_pos (hl 0 i₀) (by norm_num)
  have hlow (k : Fin (N+1)) (i : D) : 2*r₀ ≤ l k i := by
    have hm : l 0 i₀ ≤ l k i :=
      (hmin i (mem_univ i)).trans ((horder i).monotone (Fin.zero_le _))
    dsimp only [r₀]
    linarith only [hm,hl 0 i₀]
  let F := reserve977 α R r₀ (Fintype.card D)
  let B := width977 α R r₀ (Fintype.card D)
  let C₁ := (Fintype.card D : ℝ) * (2 * ((N+1:ℕ):ℝ) * (4*(4*B)^2))
  have hf : α ≤ F := le_add_of_nonneg_right (by positivity)
  refine ⟨F,C₁,hf,by unfold C₁; positivity,?_⟩
  filter_upwards [perturbed1050 l R r₀ α c C (fun k => hi k.succ)
    hr h₀ ha hc hC horder hlow] with S hp
  intro K iK nK v κ L I V iV nV P G₀ iG iCh iA σ t ht δ hd h hh a T w levels
    T₀ tF tX Γ v₁ data hg hint hat X A p g proj shift Δ hΔ
    J iJ ρ τ inv e M v₀ he hm hv d f₀ y₀ n₀ x₀ z₀ q Q r sen win base U₀
  have hpp := hp K v κ L I V P G₀ σ t ht δ hd h hh T₀ Γ v₁ data hg hint hat
    J ρ τ inv e M v₀ he hm hv d
  have hz : ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (L.lab m).series)
      (u:=L.u) (Γ.more (fun _ => 0)) Δ := by
    filter_upwards [hΔ] with m hs
    intro j
    exact ⟨(hs j).1,(add_zero _).trans (hs j).2⟩
  have out := hpp.2.2 (fun _ => 0) Γ.free_zero Δ hz
  refine ⟨out.1,fun ε heps => ?_⟩
  have hlim := out.2.eventually (gt_mem_nhds heps)
  have hsum : (∑ k, ∑ i, I.mass * δ k i/l k i) = I.mass * ∑ k, ∑ i, δ k i/l k i := by
    simp only [Finset.mul_sum,mul_div_assoc]
  rw [hsum]
  have hbill : I.mass * ((Fintype.card D : ℝ) *
      (2 * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i) =
      -(I.mass * ∑ k, ∑ i, δ k i/l k i) + I.mass * C₁/S := by
    dsimp only [C₁]
    ring
  rw [← hbill]
  filter_upwards [hlim] with m hm
  exact (sub_le_iff_le_add'.mp ((le_max_left _ _).trans hm.le))

example : spectral56 := proof56

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.proof56
