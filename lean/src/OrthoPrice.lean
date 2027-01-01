import OrthoWeight

/-! Carry the arbitrary initial length through all normalized cuts
and both simultaneous approximations. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Net
variable {A : Net K Z n}
theorem priced (L : ℝ) (h : A.Valid p cl x y c d w)
    (hb : ∀ v, A.Balanced p cl (costAt x y v) w) :
    ∃ r : InfinitePlace K → A.S → ℝ, A.UnitCuts x y c d p cl w
      (fun τ => scaled L A.X τ (r (InfinitePlace.mk τ.toRingHom))) := by
  unfold Net.Balanced at hb
  choose r hr using hb
  refine ⟨r,fun τ z k => ?_⟩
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

theorem approximate (L : ℝ) (A : System K n) (r : InfinitePlace K → A.S → ℝ) :
    ∃ (s : ℕ → Coord n A.S → K) (t : ℕ → A.S → K),
      (∀ l i, s l i ≠ 0) ∧ (∀ l j, t l j ≠ 0) ∧
      ∀ (τ : K →ₐ[ℚ] ℂ) (i j : Coord n A.S),
        Tendsto (fun l => τ (s l i * (A.X i j * Sum.elim (fun _ => (1:K)) (t l) j)))
          atTop (𝓝 (scaled L A.X τ (r (InfinitePlace.mk τ.toRingHom)) i j)) := by
  obtain ⟨s,hs,ha⟩ := SymBlock.place_scales
    (fun v : InfinitePlace K => coordsPrice n (r v) L)
  obtain ⟨t,ht,hb⟩ := SymBlock.place_scales
    (fun (v : InfinitePlace K) (j : A.S) => -r v j)
  refine ⟨s,t,hs,ht,fun τ i j => ?_⟩
  let v := InfinitePlace.mk τ.toRingHom
  have hc : Tendsto (fun l => τ (Sum.elim (fun _ => (1:K)) (t l) j))
      atTop (𝓝 (Real.exp (extras n (r v) j) : ℂ)) := by
    cases j with
    | inl _ => simp [extras]
    | inr j => simpa only [extras,Sum.elim_inr,neg_neg] using hb τ j
  have hp := (ha τ i).mul ((tendsto_const_nhds (x:=τ (A.X i j))).mul hc)
  simp only [map_mul,scaled,Matrix.of_apply,mul_assoc]
  exact hp

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms priced
#print axioms approximate
