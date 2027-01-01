import OwnerEnd

/-! Preserve the chosen owner prices in the algebraic approximation.
No re-selection of the balanced family is allowed. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Net Ortho
variable {A : Net K Z n}
theorem priced_with (L : ℝ) (h : A.Valid p cl x y c d w)
    {r : InfinitePlace K → A.S → ℝ} (hr : Balances A x y p cl w r) :
    A.UnitCuts x y c d p cl w
      (fun τ => scaled L A.X τ (r (InfinitePlace.mk τ.toRingHom))) := by
  intro τ z k
  let v := InfinitePlace.mk τ.toRingHom
  let a := coordsPrice n (r v) L
  let b := coordsPrice n (r v) (archLog ((cl z).symm x) ((cl z).symm y) τ)
  obtain ⟨D⟩ := h.guide z τ.toRingHom
  refine ⟨⟨D.activeEquiv k⟩,fun e => ?_⟩
  have hsum : (∑ i, a (e i).val) =
      ∑ j : Active (A.outgoing w z) k, b j.val := by
    rw [Equiv.sum_comp e (fun i => a i.val),active_sum,active_sum]
    have hh := hr v z k
    unfold costAt at hh
    rw [SymBlock.placeLog_eq] at hh
    exact (initial_cost A p z k (r v) L).trans hh
  have hadj := adjusted _ (D.minor k e) (fun i => a (e i).val) (fun j => b j.val) hsum
  refine Eq.mpr (congrArg Built ?_) hadj
  ext i j
  exact scaled_entry L _ _ _ _ _ _ _ _ _ _


theorem fixed_attainment {B : System K n} (hd : x*d-y*c=1) (σ : K →+* ℂ)
    (h : B.works x y c d) {r : InfinitePlace K → B.S → ℝ}
    (hb : Balances B x y allPieces label (goal allPieces n) r) :
    Attains B x y c d (limitRows B r) := by
  let C := startRows B
  have hv : C.works x y c d := start_valid h
  have hr := priced_with (Real.log hexScale) (A:=C) hv (r:=r) hb
  obtain ⟨s,t,hs,ht,ha⟩ := approximate (Real.log hexScale) C r
  exact ⟨fun l => variant (A:=C) hd hv σ (s l) (t l) (hs l) (ht l),
    fun _ => ⟨rfl,rfl,rfl⟩,ha,hr⟩

theorem attained_owners {c' d' : K} (hd : x*d-y*c=1) (hd' : x*d'-y*c'=1)
    (σ : K →+* ℂ) (d₀ : Listing (Aut K)) (hj : 0 < J) (he : Even n) :
    let B := construct x y c d n J d₀
    ∃ r : InfinitePlace K → B.S → ℝ,
      Owned B x y c d r ∧ Attains B x y c' d' (limitRows B r) := by
  obtain ⟨r,hb,ho⟩ := owners x y c d d₀ hj he
  refine ⟨r,ho,fixed_attainment hd' σ ?_ hb⟩
  apply reread hd hd' (constructed hd he hj d₀)
  exact (complete allPieces label d₀ hj he).monotone (fun _ _ _ _ => le_rfl)

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms priced_with
#print axioms fixed_attainment
#print axioms attained_owners
