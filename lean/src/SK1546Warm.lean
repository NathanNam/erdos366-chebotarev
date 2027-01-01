import SK1546Separate

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.QuotientTerm Erdos366.MixedGate Erdos366.TapPrice
open Erdos366.RawPacket Erdos366.RemovalGate
open Erdos366.BaseChange Erdos366.Projection WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open scoped BigOperators NumberField
set_option maxHeartbeats 5400000
set_option maxRecDepth 17500

omit [IsGalois ℚ E]

variable {α R : Type} [CommRing R] {u : Ultrafilter α} {T : Series u}
    {P : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {Γ : Ctx T P} {I : Sector} {tag : L → Sector} {t : Tree L Unit} {h H : ℝ}
    {z : L → ∀ i, P i → R} {y : ∀ i, P i → R}

omit [Fintype L] in
theorem warm1546 {d₀ : α → ℝ} (hd : Tendsto d₀ (u : Filter α) atTop)
    (ord : Ordered I t) (lab : labels tag t) (hh : 0 ≤ h) (top : h ≤ H)
    (sh : Shadow Γ I z t H y)
    {F : Type} [CommRing F] [Finite F] (φ : R →+* F)
    (sep : ∀ i a b, φ (y i a) = φ (y i b) → y i a = y i b)
    (ty : ∀ l, Γ.Typed (X := fun _ => R) (tag l) (z l))
    (hz : ∀ l, Γ.At (X := fun _ => R) 0 (z l))
    (hot : ∀ l, Γ.At (X := fun _ => R) (fun _ => up h) (z l)) :
    Γ.At (X := fun _ => R) (fun _ => up h) y := by
  let v : L → ∀ i, P i → F := fun l i => φ ∘ z l i
  let Y : ∀ i, P i → F := fun i => φ ∘ y i
  obtain ⟨_,_,r⟩ := sh
  have ty' (l : L) : Γ.Typed (X := fun _ => F) (tag l) (v l) :=
    (ty l).mono fun _ a => a.post φ
  have stocks : Stocks (G := fun _ => F) Γ v t ∧
      Erdos366.Literal.Hot (canonical Γ) (G := fun _ => F) (fun l => port Γ (v l)) t h := by
    clear ord r
    induction t with
    | leaf J l =>
      have e : J = tag l := lab
      subst J
      refine ⟨⟨ty' l,(hz l).map (fun _ => φ)⟩,?_⟩
      exact World.has_tap.mpr ⟨Internal.World.generic_typed (ty' l),
        reflect_tap.mpr ((hot l).map (fun _ => φ))⟩
    | node _ _ _ _ il ir =>
      exact ⟨⟨(il lab.1).1,(ir lab.2).1⟩,⟨(il lab.1).2,(ir lab.2).2⟩⟩
  have ay := Erdos366.TapPrice.available stocks.1
  obtain ⟨a,ha,_⟩ := Erdos366.QuotientTerm.realize hd ord ay (times (fun _ => F))
  have hr := (specialize_run ord ay ha h).1
  have out := (World.has_tap.mp (Erdos366.Literal.common_temp ord hh
    (fun _ => le_rfl) stocks.2 hr)).2
  have yt : Γ.Typed (X := fun _ => F) (rootSector t) Y :=
    r.1.mono fun _ b => b.post φ
  have near := Erdos366.PortGate.of_matches hd ord stocks.1 hh yt
    (r.2.2.2 (F := fun _ => F) (fun _ => φ) h hh top) ha
  have atY := near.add out
  rw [sub_add_cancel] at atY
  exact (reflect_tap.mp atY).of_factors (.of_forall sep)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.warm1546
