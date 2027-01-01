import BX78Index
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

/-- A single labelling of the leaves, shared by every place. Outside
the subtree there may be more labels, so the map is only injective. -/
def Piece (t : Tree β Unit) (δ : ℝ) (tag : β → Sector)
    (d : β → V → ℕ) (n : V → ℕ) :=
  ∃ (γ : Type) (_ : Fintype γ) (f : γ → β) (s : Tree γ Unit),
    Lists f t ∧ rename f s = t ∧
      ∀ v, ∃ l : Layout ambient (rootSector t) (n v),
        shape (plan l) = outline t ∧ Directed δ l ∧
          Indexed l (tag ∘ f) (fun j => d (f j) v) s

variable {tag : β → Sector} {d : β → V → ℕ} {n : V → ℕ}
    {t r : Tree β Unit}

theorem piece {t u : Tree β Unit} (m : Matches δ u t) (o : Ordered ambient t)
    (s : Separate t) (a : labels tag t) (h : halves d t n) :
    Piece t δ tag d n := by
  induction t generalizing u n with
  | leaf J i =>
    refine ⟨Unit,inferInstance,fun _ => i,.leaf J (),?_,rfl,fun v => ?_⟩
    · refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun j => ⟨fun e => ⟨(),e⟩,?_⟩⟩
      rintro ⟨_,e⟩
      exact e
    · change J = tag i at a
      change d i = n at h
      refine ⟨.leaf J (n v) o,rfl,trivial,?_⟩
      change Indexed (.leaf J (n v) o) (fun _ : Unit => tag i) (fun _ => d i v) (.leaf J ())
      rw [← a,h]
      exact .tip ..
  | node J x l r il ir =>
    cases x
    cases u with
    | leaf => contradiction
    | node B y p q =>
      obtain ⟨k,e,hl,hr⟩ := h
      obtain ⟨γ,g,f,L,sf,fl,lp⟩ := il m.2.2.1 o.2.2.1 s.1 a.1 hl
      obtain ⟨ρ,j,w,R,sw,wr,rp⟩ := ir m.2.2.2 o.2.2.2 s.2.1 a.2 hr
      refine ⟨γ ⊕ ρ,inferInstance,Sum.elim f w,
        .node J () (rename Sum.inl L) (rename Sum.inr R),
        join_names sf sw s.2.2,?_,fun v => ?_⟩
      · rw [rename,compose_names,compose_names]
        change Erdos366.QuotientTerm.Tree.node J () (rename f L) (rename w R) = _
        rw [fl,wr]
      · obtain ⟨u,us,ud,ui⟩ := lp v
        obtain ⟨z,zs,zd,zi⟩ := rp v
        have en : n v = 2*k v := by rw [← e,Pi.add_apply,two_mul]
        rw [en]
        refine ⟨.fork J o.1 o.2.1 u z,congrArg₂ Shape.branch us zs,
          ⟨turn_child m.1,turn_child m.2.1,ud,zd⟩,?_⟩
        exact Indexed.fork (s := L) (t := R) (Equiv.refl _) ui zi

/-- Alignment of the actual indexed tree. The positive depth is used
only at the final change of names, not for any geometric estimate. -/
theorem aligned (m : Matches δ r t) (o : Ordered ambient t)
    (s : Separate t) (a : labels tag t) (h : halves d t n)
    (all : ∀ i, occurs i t) (pos : 0 < depth t) :
    Aligned (outline r) δ (rootSector t) n tag d t := by
  obtain ⟨γ,_,f,z,hf,e,p⟩ := piece m o s a h
  let b := Equiv.ofBijective f ⟨hf.1,fun i => (hf.2 i).mp (all i)⟩
  have dp : 0 < depth z := by rwa [← e,named_height] at pos
  refine ⟨rfl,a,o,fun v => ?_⟩
  obtain ⟨l,ls,ld,li⟩ := p v
  refine ⟨l,ls.trans (same_shape m),ld,?_⟩
  have c := change_names (tag := tag) (m := fun i => d i v) b li dp
  change Indexed l tag (fun i => d i v) (rename f z) at c
  rwa [e] at c

end
end Erdos366.AlignGate
