import AR76Tree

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
variable {β δ : Type} {I B C J : Sector} {h r : ℝ}
    {t v : Tree β δ} {f : δ → ∀ i, G i →+ G i →+ G i} {x : β → W.Val G} {y z : W.Val G}

theorem mix_floor (b : B ≤ I) (c : C ≤ I) (m : ∀ i, G i →+ G i →+ G i)
    (ty : W.Has (Probe.tap 0 : Probe T B G) y) (tz : W.Has (Probe.tap 0 : Probe T C G) z) :
    W.Has (Probe.tap 0 : Probe T I G) (mix W m y z) := by
  obtain ⟨ty,fy⟩ := World.has_tap.mp ty
  obtain ⟨tz,fz⟩ := World.has_tap.mp tz
  let g : ∀ i, G i → G i → G i := fun i a d => m i a d
  exact World.has_tap.mpr ⟨(ty.mono b).map₂ (tz.mono c) g,fy.map₂ fz g⟩

theorem realize {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I t) (hx : Available W x t) (f : δ → ∀ i, G i →+ G i →+ G i) :
    ∃ y, Realizes W I f x t y ∧ W.Has (Probe.tap 0 : Probe T (rootSector t) G) y := by
  induction t with
  | leaf B n => exact ⟨x n,rfl,hx⟩
  | node J m l r il ir =>
    obtain ⟨a,ra,ha⟩ := il ht.2.2.1 hx.1
    obtain ⟨b,rb,hb⟩ := ir ht.2.2.2 hx.2
    have hu := mix_floor (inside ht.2.2.1) (inside ht.2.2.2) (f m) ha hb
    obtain ⟨y,hy⟩ := simultaneous hd ht.1 hu
    exact ⟨y,⟨a,b,ra,rb,hy⟩,inherit_floor ht.1 hu hy⟩

theorem specialize_run (ht : Ordered I t) (hx : Available W x t)
    (hy : Realizes W I f x t y) (h : ℝ) :
    Approx W I f x h t y ∧ W.Has (Probe.tap 0 : Probe T (rootSector t) G) y := by
  induction t generalizing y with
  | leaf B n =>
    change y = x n at hy
    subst y
    exact ⟨rfl,hx⟩
  | node J m l r il ir =>
    obtain ⟨a,b,ra,rb,g⟩ := hy
    obtain ⟨la,ha⟩ := il ht.2.2.1 hx.1 ra
    obtain ⟨lb,hb⟩ := ir ht.2.2.2 hx.2 rb
    have hu := mix_floor (inside ht.2.2.1) (inside ht.2.2.2) (f m) ha hb
    have e := at_height ht.1 hu g h
    exact ⟨⟨a,b,la,lb,e⟩,e.1⟩

end
end Erdos366.QuotientTerm
