import BX78Angles
namespace Erdos366.AlignGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 6600
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate Erdos366.RecursiveGate
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.VectorGate Erdos366.JointGate
open Erdos366.SameGate Erdos366.ShadowAngles
open Erdos366.FreshGate (strip)
open Erdos366.QuotientTerm (depth)
open Erdos366.ShadowAngles (ambient)
variable {β γ ρ V : Type} {δ : ℝ}

theorem compose_names (f : β → γ) (g : γ → ρ) (t : Tree β Unit) :
    rename g (rename f t) = rename (g ∘ f) t := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ il ir => rw [rename,rename,rename,il,ir]

theorem named_height (f : β → γ) (t : Tree β Unit) :
    depth (rename f t) = depth t := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ il ir => simp only [rename,Erdos366.QuotientTerm.depth,il,ir]

/-- The constructor at a tip uses Unit. At a fork, postcompose its
bijection and leave all the choices inside both children untouched. -/
theorem change_names {B : Sector} {n : ℕ} {l : Layout ambient B n}
    {s : Tree γ Unit} {tag : β → Sector} {m : β → ℕ} (e : γ ≃ β)
    (a : Indexed l (tag ∘ e) (m ∘ e) s) (pos : 0 < depth s) :
    Indexed l tag m (rename e s) := by
  generalize ht : tag ∘ ⇑e = tag' at a
  generalize hm : m ∘ ⇑e = m' at a
  cases a with
  | tip => exact (Nat.lt_irrefl 0 pos).elim
  | @fork _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t f L R =>
    subst tag' m'
    rw [rename,compose_names,compose_names]
    exact Indexed.fork (s := s) (t := t) (f.trans e) L R

/-- Image equality keeps track even of labels missing from a subtree. -/
def Lists (f : γ → β) (t : Tree β Unit) :=
  Function.Injective f ∧ ∀ i, occurs i t ↔ ∃ a, f a = i

theorem join_names {l r : Tree β Unit} {J : Sector}
    {f : γ → β} {g : ρ → β} (x : Lists f l) (y : Lists g r)
    (sep : ∀ i, occurs i l → ¬occurs i r) :
    Lists (Sum.elim f g) (.node J () l r) := by
  constructor
  · rintro (u|u) (v|v) eq
    · exact congrArg Sum.inl (x.1 eq)
    · exact (sep (g v) ((x.2 _).mpr ⟨u,eq⟩) ((y.2 _).mpr ⟨v,rfl⟩)).elim
    · exact (sep (f v) ((x.2 _).mpr ⟨v,rfl⟩) ((y.2 _).mpr ⟨u,eq⟩)).elim
    · exact congrArg Sum.inr (y.1 eq)
  · intro i
    rw [occurs,x.2,y.2]
    constructor
    · rintro (⟨u,h⟩|⟨u,h⟩)
      · exact ⟨.inl u,h⟩
      · exact ⟨.inr u,h⟩
    · rintro ⟨u|u,h⟩
      · exact .inl ⟨u,h⟩
      · exact .inr ⟨u,h⟩

end
end Erdos366.AlignGate
