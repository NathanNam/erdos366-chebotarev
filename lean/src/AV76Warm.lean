import AV76Code


namespace Erdos366.Literal
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α β δ : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {I J : Sector} {h H : ℝ} {x y : W.Val G}

theorem warm_piece (j : J ≤ I) (hh : 0 ≤ h) (he : h ≤ H)
    (hx : W.Has (Probe.tap (up h) : Probe T I G) x) (f : Piece W I J H x y) :
    W.Has (Probe.tap (up h) : Probe T J G) y := by
  have a : (Probe.mask J 0 (up h) : Probe T I G) ≤ Probe.tap (up h) :=
    Probe.mask_le_tap j fun _ _ => by simpa only [temp_zero,temp_up] using hh
  have b : (Probe.mask J 0 (up h) : Probe T I G) ≤ Probe.mask J 0 (up H) :=
    both_lower j (fun _ _ => le_rfl) (fun _ _ => by simpa only [temp_up] using he)
  have p := (hx.mono a).sub (f.2.mono b)
  rw [sub_sub_cancel] at p
  exact World.has_tap.mpr ⟨f.1.typed,on_piece j f.1.typed p⟩

variable {m : δ → ∀ i, G i →+ G i →+ G i} {z : β → W.Val G} {t : Tree β δ}

def Hot (W : World T) (z : β → W.Val G) (t : Tree β δ) (h : ℝ) :=
  Leaves (fun J n => W.Has (Probe.tap (up h) : Probe T J G) (z n)) t

/-- When every leaf is raised to the same temperature, there is no
loss at the gates below the common cutoff. The leaf case needs no cutoff. -/
theorem common_temp (ht : Ordered I t) (hh : 0 ≤ h)
    (he : 0 < depth t → h ≤ H) (hx : Hot W z t h) (hy : Approx W I m z H t y) :
    W.Has (Probe.tap (up h) : Probe T (rootSector t) G) y := by
  induction t generalizing y with
  | leaf B n =>
    change y = z n at hy
    subst y
    exact hx
  | node J a l r il ir =>
    have k := he (by rw [depth];omega)
    obtain ⟨s,v,hs,hv,p⟩ := hy
    have u := World.has_tap.mp (il ht.2.2.1 (fun _ => k) hx.1 hs)
    have w := World.has_tap.mp (ir ht.2.2.2 (fun _ => k) hx.2 hv)
    refine warm_piece ht.1 hh k ?_ p
    let op : ∀ i, G i → G i → G i := fun i x y => m a i x y
    exact World.has_tap.mpr ⟨(u.1.mono (inside ht.2.2.1)).map₂
      (w.1.mono (inside ht.2.2.2)) op, u.2.map₂ w.2 op⟩

end
end Erdos366.Literal
