import JetStep
import JetSplice

/-! Splice the actual filtrations of all attained layers. Once the
filtration exists, its total agrees with the independent size formula. -/
namespace Global366.Jet.Table
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} {F : Fontaine p} {S ι : Type} [CommRing S] {m : ℕ}
variable (B : Table F S ι m)

theorem refined_start : RRefined F B.up (B.Q 0) 0 := by
  let _ := B.q_zero
  let _ : Module F.A (B.Q 0) := Module.compHom _ B.up
  exact Refined.zero (B.Q 0)

variable [DecidableEq ι]
variable (layer : ∀ k i, IsLeast (B.values k i) (sInf (B.values k i)) →
    RRefined F B.up (B.Layer k i)
      (B.discount i * (sInf (B.values k i) + ord p ((B.pt i).θ (B.den i)))))
include layer

theorem refined_step (k : ι → ℕ) (i : ι) (v : ℝ)
    (h : IsLeast (B.values k i) (sInf (B.values k i))) (hv : RRefined F B.up (B.Q k) v) :
    RRefined F B.up (B.Q (bump k i))
      (v + B.discount i * (sInf (B.values k i) + ord p ((B.pt i).θ (B.den i)))) := by
  let f := B.request (bump k i)
  let π := dropAt (fun j => (B.pt j).ξ) k i
  let e := atLayer (x := fun j => (B.pt j).ξ) k i (B.pt i).reg
  obtain ⟨hinj,hex,hsur⟩ := OneLayer.one_layer f π e (drop_surj _ _ _)
  have hold : RRefined F B.up
      (Target (fun j => (B.pt j).ξ) k ⧸ LinearMap.range (π.comp f)) v := by
    unfold π f
    rw [B.drop_request]
    exact hv
  rw [add_comm]
  exact rrefined_exact F B.up _ _ hinj hex hsur (layer k i h) hold

theorem refined_walk_from (k l : ι → ℕ) (v : ℝ) (start : RRefined F B.up (B.Q k) v)
    (L : List ι) (hc : ∀ j, k j + L.count j = l j) (h : B.Attained k L) :
    RRefined F B.up (B.Q l) (RLength F B.up (B.Q l)) := by
  induction L generalizing k v with
  | nil =>
    have he : k = l := funext fun j => by simpa using hc j
    subst l
    rw [RSize.eq_length F B.up (rrefined_sized F B.up start)]
    exact start
  | cons i L ih =>
    rw [Attained] at h
    have ht (j : ι) : bump k i j + L.count j = l j := by
      have hh := hc j
      by_cases hj : j = i <;> simp [bump,hj,Ne.symm] at hh ⊢
      all_goals omega
    exact ih _ _ (B.refined_step layer k i v h.1 start) ht h.2

theorem refined_quotient [Fintype ι] (k : ι → ℕ) (L : List ι)
    (hc : ∀ j, L.count j = k j) (h : B.Attained 0 L) :
    RRefined F B.up (B.Q k) (B.cost 0 L + B.denCost k) := by
  rw [← RSize.eq_length F B.up (B.sized_quotient k L hc h)]
  exact B.refined_walk_from layer 0 k 0 B.refined_start L (fun j => by simpa using hc j) h

end
end Global366.Jet.Table
#print axioms Global366.Jet.Table.refined_start
#print axioms Global366.Jet.Table.refined_step
#print axioms Global366.Jet.Table.refined_walk_from
#print axioms Global366.Jet.Table.refined_quotient
