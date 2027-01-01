import D57Error
namespace Erdos366.Score
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open Filter Topology
open Erdos366.Hermite
variable (c : ℝ) (A : Point n → ℝ)

def zone (d : ℝ) : Set (Point n × Err n) :=
  {t | ‖t.1.1‖ < 1 ∧ ‖(perturb c t.1 t.2).1‖ < 1 ∧
    |A (perturb c t.1 t.2) - A t.1| < d}

theorem zone_open (hA : ∀ p : Point n, ‖p.1‖ < 1 → ContinuousAt A p) (d : ℝ) :
    IsOpen (zone c A d) := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨h₁,h₂,h₃⟩
  have h := perturb_cont (n := n) c
  have h₄ : ContinuousAt (fun z : Point n × Err n =>
      |A (perturb c z.1 z.2) - A z.1|) t :=
    (((hA _ h₂).comp_of_eq (h.continuousAt (x := t)) rfl).sub ((hA _ h₁).comp_of_eq (continuous_fst.continuousAt (x := t)) rfl)).abs
  have h₅ : ∀ᶠ z : Point n × Err n in 𝓝 t, ‖z.1.1‖ < 1 :=
    continuous_fst.fst.norm.continuousAt.eventually_lt continuousAt_const h₁
  have h₆ : ∀ᶠ z : Point n × Err n in 𝓝 t, ‖(perturb c z.1 z.2).1‖ < 1 :=
    h.fst.norm.continuousAt.eventually_lt continuousAt_const h₂
  exact h₅.and (h₆.and (h₄.eventually_lt continuousAt_const h₃))

/-- An open tube around every compact family of targets inside the operator
ball. Errors are measured before scaling in the maximum norm on coordinates. -/
theorem tube (hA : ∀ p : Point n, ‖p.1‖ < 1 → ContinuousAt A p) {K : Set (Point n)}
    (hc : IsCompact K) (hk : ∀ p ∈ K, ‖p.1‖ < 1) {d : ℝ} (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K, ∀ x : Err n, ‖x‖ < ε →
      ‖(perturb c p x).1‖ < 1 ∧ |A (perturb c p x) - A p| < d := by
  have h : K ×ˢ ({0} : Set (Err n)) ⊆ zone c A d := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    change x = 0 at hx
    subst x
    exact ⟨hk p hp,by rw [perturb_zero]; exact hk p hp,
      by rw [perturb_zero,sub_self,abs_zero]; exact hd⟩
  obtain ⟨_,V,_,hv,hu,h0,hs⟩ :=
    generalized_tube_lemma hc isCompact_singleton (zone_open c A hA d) h
  obtain ⟨ε,he,hb⟩ := Metric.isOpen_iff.mp hv 0 (h0 (Set.mem_singleton _))
  refine ⟨ε,he,?_⟩
  intro p hp x hx
  have hx' : x ∈ V := hb (by rwa [Metric.mem_ball,dist_zero_right])
  exact (hs (show (p,x) ∈ _ ×ˢ V from ⟨hu hp,hx'⟩)).2
end
end Erdos366.Score
