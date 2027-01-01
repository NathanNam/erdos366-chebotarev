import JetRestrictExact
import JetResidue
import JetOffsetWalk

/-! From the exact sequence at one request to the normalized length of the
whole cokernel. Only the attained minima along the chosen schedule enter. -/
namespace Global366.Jet.Table
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} {F : Fontaine p} {S ι : Type} [CommRing S] {m : ℕ}
variable (B : Table F S ι m)

theorem q_zero : Subsingleton (B.Q 0) := by
  have h (x : B.Q 0) : x = 0 := by
    obtain ⟨v,rfl⟩ := (LinearMap.range (B.request 0)).mkQ_surjective x
    have hv : v = 0 := by
      funext i
      obtain ⟨a,ha⟩ := mk_surj (B.pt i).ξ 0 (v i)
      change v i = 0
      rw [← ha,mk_zero_iff,pow_zero]
      exact one_dvd _
    rw [hv,map_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

theorem sized_start : RSize F B.up (B.Q 0) 0 := by
  let _ := B.q_zero
  let _ : Module F.A (B.Q 0) := Module.compHom _ B.up
  exact sized_zero F (B.Q 0)

def volume [Fintype ι] (k : ι → ℕ) := RLength F B.up (B.Q k) - B.denCost k

variable [DecidableEq ι]

theorem sized_step (k : ι → ℕ) (i : ι) (v : ℝ)
    (h : IsLeast (B.values k i) (sInf (B.values k i))) (hv : RSize F B.up (B.Q k) v) :
    RSize F B.up (B.Q (bump k i))
      (v + B.discount i * (sInf (B.values k i) + ord p ((B.pt i).θ (B.den i)))) := by
  let f := B.request (bump k i)
  let π := dropAt (fun j => (B.pt j).ξ) k i
  let e := atLayer (x := fun j => (B.pt j).ξ) k i (B.pt i).reg
  obtain ⟨hinj,hex,hsur⟩ := OneLayer.one_layer f π e (drop_surj _ _ _)
  have hold : RSize F B.up
      (Target (fun j => (B.pt j).ξ) k ⧸ LinearMap.range (π.comp f)) v := by
    unfold π f
    rw [B.drop_request]
    exact hv
  rw [add_comm]
  exact rsize_exact F B.up _ _ hinj hex hsur (B.sized_layer k i h) hold

variable [Fintype ι]

theorem sized_quotient (k : ι → ℕ) (L : List ι) (hc : ∀ j, L.count j = k j)
    (h : B.Attained 0 L) :
    RSize F B.up (B.Q k) (B.cost 0 L + B.denCost k) :=
  B.sized_walk B.sized_start B.sized_step k L hc h

theorem volume_eq_cost (k : ι → ℕ) (L : List ι) (hc : ∀ j, L.count j = k j)
    (h : B.Attained 0 L) : B.volume k = B.cost 0 L := by
  rw [volume,RSize.eq_length F B.up (B.sized_quotient k L hc h),add_sub_cancel_right]

end
end Global366.Jet.Table
#print axioms Global366.Jet.Table.q_zero
#print axioms Global366.Jet.Table.sized_start
#print axioms Global366.Jet.Table.sized_step
#print axioms Global366.Jet.Table.sized_quotient
#print axioms Global366.Jet.Table.volume_eq_cost
