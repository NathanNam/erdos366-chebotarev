import AS76Square

namespace Erdos366.BaseChange
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm
open scoped Classical
open Filter

variable {X Y Z U V W ι β δ : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] [Fintype U] [Nonempty U] [Fintype V] [Nonempty V]
    [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]
    {A : Env X} {B : Env Y} {C : Env Z} {D : Env U} {E : Env V} {G : Env W}
    {I J : Sector} {H S s a : ℝ} {p : Path A B} {p' : Path D E} {q : Path B C} {q' : Path E G}
    {σ : U → X} {τ : V → Y} {ρ : W → Z}

def liftOne (σ : U → X) (ι : Type) (r : ℕ) (w : U × Fresh ι r) : X × Fresh ι r :=
  (σ w.1,w.2)

def extend (σ : U → X) (g : Plan) (ι : Type) : Stage g U ι → Stage g X ι :=
  liftOne (liftOne σ ι g.r) ι g.q

omit [Nonempty X] [Nonempty U] in
theorem cut_pull {L : PriceModel} (b : Body L X) (σ : U → X) (v : X → Vec ι)
    (r : ℕ) (P : Plane) (d H s : ℝ) :
    cut (b.comap σ) (v ∘ σ) r d P H s = (cut b v r d P H s).comap (liftOne σ ι r) := by
  unfold cut attach Splice.base
  simp only [Body.comap_add,Body.comap_comap,Body.comap_tap]
  rfl

omit [Nonempty X] [Nonempty U] in
theorem pair_pull {L : PriceModel} (g : Plan) (b : Body L X) (c : Body L U)
    (σ : U → X) (v : X → Vec ι) (H s : ℝ) :
    attachPair g (b.comap σ+c) (v ∘ σ) H s =
      (attachPair g b v H s).comap (extend σ g ι) + c.comap (previous g U ι) := by
  unfold attachPair
  rw [Nested.commute, Body.comap_comap]
  unfold build
  rw [cut_pull]
  exact congrArg (· + c.comap (previous g U ι))
    (cut_pull (cut b v g.r g.d₁ g.p₁ H s) (liftOne σ ι g.r)
      (keep (X := X) (ι := ι) (r := g.r)) g.q g.p₂ g.d₂ H s)

omit [Fintype X] [Nonempty X] [Fintype U] [Nonempty U] in
theorem local_extend (h : D.Local A σ) (g : Plan) (J : Sector) (ι : Type)
    [Fintype ι] [DecidableEq ι] :
    (env g D J ι).Local (env g A J ι) (extend σ g ι) :=
  fun _ _ _ e => ⟨⟨h e.1.1,e.1.2⟩,e.2⟩

theorem read_pull (h : D.Local A σ) (g : Plan) (J : Sector) (v : X → Vec ι)
    {α : Type} {u : Ultrafilter α} (T : Series u) (H s : ℝ) :
    stageRead T g D J (v ∘ σ) H s =
      (stageRead T g A J v H s).comap (fun _ => extend σ g ι) := by
  have hl : ∀ᶠ _i : α in u, (env g D J ι).Local (env g A J ι) (extend σ g ι) :=
    .of_forall fun _ => local_extend h g J ι
  unfold stageRead readings
  simp only [Read.comap_sup hl,Read.comap_tap hl]
  rfl

theorem pair_square (h : D.Local A σ) (g : Plan) (J : Sector) (v : X → Vec ι) (H : ℝ) :
    Square (cutPath g A J v H) (cutPath g D J (v ∘ σ) H) σ (extend σ g ι) := by
  refine ⟨h,local_extend h g J ι,rfl,?_,?_,fun _ _ => rfl,
    fun b c s => pair_pull g b c σ v H s,fun T s => read_pull h g J v T H s⟩
  · rintro u ⟨⟨x,j⟩,k⟩ hx
    change x = σ u at hx
    subst x
    refine ⟨((u,j),k),⟨rfl,rfl⟩,?_⟩
    rintro ⟨⟨w,z⟩,t⟩ ⟨e,hz⟩
    change w = u at e
    have he := congrArg (fun v => v.1.2) hz
    have ht := congrArg Prod.snd hz
    exact Prod.ext (Prod.ext e he) ht
  · intro K w w' hd hb
    exact ⟨⟨hd,hb.1.2⟩,hb.2⟩

end
end Erdos366.BaseChange
