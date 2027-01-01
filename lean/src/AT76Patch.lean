import AT76Swap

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

/-- A patch is the transfer probe with identity map. This representative
retains the fresh value rather than merely its existential property. -/
def glue (J : Sector) (R S : Raw T G) : Raw T G :=
  R.tr J S (fun _ => .id _)

def fresh (P : α → Type) (J : Sector) (R S : Raw T G) :
    ∀ i, P i × (glue J R S).Y i → G i :=
  fun _ z => z.2.1

theorem unpack (Γ : Ctx T P) (x : ∀ i, P i → G i) (J : Sector) (R S : Raw T G) :
    let E := Γ.att (glue J R S) x
    let y := fresh P J R S
    E.Typed J y ∧ E.Supplies R y ∧ E.Supplies S (fun i z => x i z.1 + y i z) := by
  intro E y
  have a : E.Typed J y := .of_forall fun _ _ _ h => h.2.1 le_rfl
  have b : E.Occurs (R.prod S) (fun i z => (y i z,x i z.1 + y i z)) := by
    refine ⟨fun _ z => z.2.2, .of_forall fun _ _ _ _ h => h.2.2, ?_⟩
    apply Ctx.free_valid (R.prod S).valid
    filter_upwards with i
    refine ⟨(Γ.b i).comap Prod.fst, ?_⟩
    dsimp only [E,Ctx.att,glue,Raw.tr]
    rw [Body.comap_comap]
    rfl
  exact ⟨a,Ctx.supplies_prod.mp b.supplies⟩

def high (T : Series u) (G : α → Type) [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (I J : Sector) (d : α → ℝ) : Internal.Probe T I G :=
  (Probe.tapSeq (fun i => up (d i)) : Probe T J G).focus I 0

theorem patch_free {d : α → ℝ} (hJ : J ≤ I)
    (hx : (canonical Γ).Has (Probe.tap 0 : Probe T I G) (port Γ x)) :
    Γ.Supplies (glue J (Raw.tap 0) (high T G I J d).rep) x := by
  let p : Probe T J G := Probe.tapSeq (fun i => up (d i))
  obtain ⟨y,hy,hz⟩ := focus_fragment hJ hx p
  apply Internal.World.generic_supplies (Γ := Γ) (x := x) |>.mp
  have h : (Internal.World.ofCtx Γ).Has
      (Internal.Probe.mk I (glue J (Raw.tap 0) (high T G I J d).rep)) (port Γ x) := by
    apply (Internal.World.has_mk_tr (f := fun _ => AddMonoidHom.id _) hJ).mpr
    refine ⟨-y,World.Has.neg hy,?_⟩
    rw [Internal.Probe.mk_rep]
    change (canonical Γ).Has (p.focus I 0) (port Γ x + -y)
    rwa [← sub_eq_add_neg]
  exact (Internal.World.has_mk.mp h).2

end
end Erdos366.TapPrice
