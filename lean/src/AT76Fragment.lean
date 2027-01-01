import AT76Patch

namespace Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

/-- Actual port staying available at the floor. -/
def Floor (Γ : Ctx T P) (I : Sector) (x : ∀ i, P i → G i) :=
  Γ.Typed I x ∧ Γ.At 0 x

omit [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)] in
theorem floor_pull (h : Floor Γ I x) (e : Γ.Ext Δ j) :
    Floor Δ I (fun i => x i ∘ j i) := ⟨h.1.ext e,h.2.ext e⟩

theorem floor_has (h : Floor Γ I x) :
    (canonical Γ).Has (Probe.tap 0 : Probe T I G) (port Γ x) :=
  World.has_tap.mpr ⟨Internal.World.generic_typed (Γ := Γ) (x := x) h.1,
    Internal.World.generic_at (Γ := Γ) (x := x) h.2⟩

def chip (T : Series u) (G : α → Type) [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (I J : Sector) (d : α → ℝ) := glue J (Raw.tap 0) (high T G I J d).rep

def get (P : α → Type) (T : Series u) (G : α → Type)
    [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (I J : Sector) (d : α → ℝ) : ∀ i, P i × (chip T G I J d).Y i → G i :=
  -fresh P J (Raw.tap 0) (high T G I J d).rep

theorem fragment_port {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop) (hJ : J ≤ I)
    (hy : Floor Γ J y) (hx : Γ.Typed I x)
    (m : Γ.Supplies (high T G I J d).rep (x-y)) :
    Fragment (canonical Γ) I J (port Γ x) (port Γ y) := by
  have a := (World.has_tap.mp (floor_has hy)).1
  have b : (canonical Γ).Typed I (port Γ x) :=
    Internal.World.generic_typed (Γ := Γ) (x := x) hx
  have c : (Internal.World.ofCtx Γ).Has (high T G I J d) (port Γ x - port Γ y) :=
    Internal.World.has_iff.mpr ⟨b.sub (a.mono hJ),
      (Internal.World.generic_supplies (Γ := Γ) (x := x-y)).mpr m⟩
  refine ⟨a, fun h => ⟨0,?_⟩⟩
  rw [up_zero]
  apply World.Has.mono (P := (Probe.mask J 0 (up h) : Probe T I G))
    (Q := (Probe.tapSeq (fun i => up (d i)) : Probe T J G).focus I 0) c
  apply Probe.focus_mono hJ
  apply Probe.tapSeq_mono
  exact (tendsto_atTop.mp hd h).mono fun i hi t _ => by simpa only [temp_up] using hi

end
end Erdos366.TapPrice
