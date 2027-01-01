import SK184TileData

namespace Erdos366.Skeleton.Neutral
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8200

variable {K : Type} [Field K] [NumberField K]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {ι : Gal(K/ℚ) → Type} [∀ σ, Fintype (ι σ)]
  {I : Sector} {t : ℝ} {D : ∀ σ, ι σ → Band}

/-- A typed residue estimate on the lower sector extends to the
whole of that sector. -/
theorem tileFocus184 {W : World L.series} {c : Cut} {g : ℝ → ℝ}
    {x : W.Val (fun _ => 𝓞 K)}
    (hx : L.RealizesProfile W c g x) (ht : W.Typed c.J x) :
    L.RealizesProfile W (.full c.J) g x := by
  refine ⟨ht, hx.floor, ?_⟩
  rw [ScaledModel.view_full, ← L.view_res (c := c)]
  exact (World.has_res c.le).mpr ⟨ht.map _, hx.has⟩

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  (c : Cut) {f : X → 𝓞 K} {T : Test K A}

omit [Finite X] [Nonempty X] in
theorem tileTyped184 (hf : A.Typed c.I f) (n : ℕ) :
    (A.prod (Env.atom c.J (ModO K n))).Typed c.I (fun x => f x.1 + tileRep184 x.2) := by
  intro x y h
  simp only [hf h.1, h.2 c.le]

/-- The residue test and the tapped test fit inside a single sum tap.
Each conjugate is needed only on the bands assigned to it. -/
theorem tileDecouple184 {n : ℕ} [NeZero n] [L.WindowLaws]
    (hf : A.Typed c.I f) (hw : HasWindows184 c L D t f T) :
    ((T + Test.tap ⟨c, f, hf, 0⟩ t).read L).cost + ((tile184 c.J t D n).read L).cost ≤
      ((T.read L).left (fun _ => Env.atom c.J (ModO K n)) ⊔
        Read.tapMod c t 0 (fun x => f x.1 + tileRep184 x.2)).cost := by
  refine Read.cost_decouple ?_ (Read.tapMod c t 0 tileRep184) ?_
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_left, World.sees_tapMod (tileTyped184 c hf n), World.sees_right]
    rintro ⟨⟨ha, ht⟩, -, hs⟩
    have hy := (World.assigns_prod.mp ha).2
    refine ⟨ha, (seesTile184 hy).mpr fun σ i => ?_⟩
    refine tileFocus184 ?_ ((World.assigns_atom.mp hy).1.map fun _ y => σ • tileRep184 y)
    have hp := ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ hs) (D σ i)
    exact (hp.sub (hw W _ ht σ i)).congr (.of_forall fun j => funext fun ω => by simp)
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_sup, World.sees_left,
      World.sees_tapMod (tileTyped184 c hf n), World.sees_right,
      World.sees_tapMod (Env.typed_atom.mono c.le), World.sees_left, Test.read_add,
      World.sees_sup, Test.read_tap, Tap.sees_read]
    rintro ⟨⟨⟨ha, ht⟩, -, hs⟩, -, -, hy⟩
    exact ⟨ha, ht, (World.assigns_prod.mp ha).1,
      (hs.sub hy).congr (.of_forall fun j => funext fun ω => by simp)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tileFocus184
#print axioms Erdos366.Skeleton.Neutral.tileTyped184
#print axioms Erdos366.Skeleton.Neutral.tileDecouple184
