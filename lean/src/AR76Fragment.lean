import AR76Focus

namespace Erdos366.QuotientTerm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {I B C J K : Sector} {a b : Plane} {x y z : W.Val G} {h : ℝ}

/-- Congruence across J at every scalar height. The exterior floor can
vary with the height. We derive the fragment's floor from its input. -/
def Fragment (W : World T) (I J : Sector) (x y : W.Val G) :=
  W.Typed J y ∧ ∀ h : ℝ, ∃ c : ℝ,
    W.Has (Probe.mask J (up c) (up h) : Probe T I G) (x-y)

/-- A single witness for all real heights, in this same saturated world. -/
theorem simultaneous {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (j : J ≤ I) (hx : W.Has (Probe.tap 0 : Probe T I G) x) :
    ∃ y, Fragment W I J x y := by
  let P : Probe T J G := Probe.tapSeq (fun i => up (d i))
  obtain ⟨y,hy,m⟩ := focus_fragment j hx P
  refine ⟨y,hy.typed,fun h => ⟨0,?_⟩⟩
  rw [up_zero]
  apply m.mono
  apply Probe.focus_mono j
  apply Probe.tapSeq_mono
  exact (tendsto_atTop.mp hd h).mono fun i hi t _ => by simpa only [temp_up] using hi

theorem inherit_floor (j : J ≤ I) (hx : W.Has (Probe.tap 0 : Probe T I G) x)
    (f : Fragment W I J x y) : W.Has (Probe.tap 0 : Probe T J G) y := by
  obtain ⟨c,hc⟩ := f.2 0
  rw [up_zero] at hc
  have ha : (Probe.mask J (up (min c 0)) 0 : Probe T I G) ≤ Probe.tap 0 := by
    apply Probe.mask_le_tap j
    intro t _
    simpa only [temp_up,temp_zero] using min_le_right c 0
  have hb : (Probe.mask J (up (min c 0)) 0 : Probe T I G) ≤ Probe.mask J (up c) 0 :=
    both_lower j (fun t _ => by simpa only [temp_up] using min_le_left c 0) (fun _ _ => le_rfl)
  have h := (hx.mono ha).sub (hc.mono hb)
  rw [sub_sub_cancel] at h
  exact World.has_tap.mpr ⟨f.1,on_piece j f.1 h⟩

theorem at_height (j : J ≤ I) (hx : W.Has (Probe.tap 0 : Probe T I G) x)
    (f : Fragment W I J x y) (h : ℝ) : Piece W I J h x y := by
  obtain ⟨c,hc⟩ := f.2 h
  have hy := inherit_floor j hx f
  have lo : W.Has (Probe.tap 0 : Probe T I G) (x-y) := by
    exact hx.sub (World.has_tap.mpr ⟨f.1.mono j,(World.has_tap.mp hy).2⟩)
  refine ⟨hy,(World.has_sup.mpr ⟨hc,lo⟩).mono ?_⟩
  apply Probe.le_of_res j
  · rw [Probe.res_sup _ _ j,Probe.res_mask _ _ j,Probe.res_mask _ _ j]
    exact le_sup_left
  · intro K k hk
    rw [Probe.res_sup _ _ k,Probe.res_mask_apart _ _ j k hk,Probe.res_tap _ k]
    exact le_sup_right

end
end Erdos366.QuotientTerm
