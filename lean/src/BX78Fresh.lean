import BX78Precision
import BX78Price
namespace Erdos366.AlignGate
open Erdos366.BillGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof
open NumberField Module
open scoped Classical Topology
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate
variable {β : Type}
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

variable {E : Type} [Field E] [NumberField E] {Z : Type} [Fintype Z]
  {G D : ℕ} [Fintype β]


open Erdos366.DigitMotion (letters)
open Erdos366.JointGate (Aligned)
open Erdos366.SiteGate (Shape offset levels)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Transcendence.Arith WindowPrice

variable {F : Type} [Field F] [NumberField F]

/-- One specified table for the entire family of zero models. In each
model the same extension works for all sizes, heights and accuracies. -/
def LowerTable (P : WindowPrice.System F) (S : Shape) (R : ℝ) (A : Sites (𝓞 E) Z (batch G)) (D : ℕ)
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (L : β → Set (Fin (batch G) → 𝓞 E)) [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    (I : Sector) (t : Tree β Unit) (tag : β → Sector) (size : ℝ) (n : Z → ℕ) (w : ℝ) :=
  let U := background (fun n => ↥(L n)) tag
  let x := Erdos366.ImageGate.inputs M L
  let basis := table A.pos A.delta (frame E)
  let op : Unit → Law (Fin (batch G) × Index E) := fun _ => coordinates basis
  ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V : Env Y) (p : Path U V)
    (v : Y → Vec (Fin (batch G) × Index E)) (r : Design),
    Form I (slack G) (cap t G) op x t p v ∧ Layout I (slack G) (cap t G) op r x t p v ∧
    V.Typed (rootSector t) v ∧
    (∀ y i (σ : E →+* ℂ), ‖σ (frame E (fun j => v y (i,j)))‖ ≤ exp size) ∧
    Priced (slack G) (cap t G) x t p v ∧
    (∃ n, Fits v n ∧ ∀ y y', Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y) =
      Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y') → v y = v y') ∧

    ∀ (place : FinPlace F) (model : ScaledModel place 0), model.testPrice.SameTaps P.C →
      let Γ := letters model.series tag (fun l => ↥(L l))
      ∃ k : ∀ i, Copy (Γ.A i) Y,
        Same p (fun _ => id) Γ k I (slack G) (cap t G) op r x t v ∧
        ∃ Δ : Ctx model.series (fun i => (k i).V),
          Estimate p Γ k x t v (fun _ => 1) (cap t G) (slack G) (fun _ => id) Δ ∧
          (∀ C : ℝ, Ready D (finrank ℚ E) G C → Within p Γ k Δ (fun _ => 1) t G C) ∧
          LiteralRates D (finrank ℚ E) G 1 p I op x t v Γ (fun _ => id) k Δ ∧
          ImageRates A D M I t v Γ (fun _ => id) k Δ 1 ∧
          ∀ B c : ℝ, 0 < c → (∀ i, c*batch G ≤ n i) →
            1 ≤ B → (∀ i, (n i:ℝ) ≤ B) →
            B ≤ (⌈exp ((log G)^2)⌉₊:ℝ) * (G:ℝ)^R →
            ∀ h : ℝ, 0 ≤ h → h ≤ marker G →
            ∀ C : ℝ, Ready D (finrank ℚ E) G C →
              Asymptotic.const model.U ((batch G:ℝ) * (rootSector t).mass *
                (h*finrank ℚ E*w*(1-Erdos366.VectorGate.rate S (Erdos366.SiteGate.offset G) (c*batch G)-
                  penalty (Erdos366.SiteGate.levels S) (Erdos366.SiteGate.offset G) B))) -
              Erdos366.ShadowGate.budget model.U t G C (fun _ => 1) ≤
                Erdos366.ReplaceGate.charge Δ (fun i y => Erdos366.RingGate.reduction A n
                  (basis (v ((k i).top y)))) h

/-- Obtain the lower estimate for a fixed arithmetic choice. The
scaled model gives the divergence used to evaluate the term. -/
theorem fresh_lower {P : WindowPrice.System F} {S : Shape} {R : ℝ}
    {A : Sites (𝓞 E) Z (batch G)}
    {M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)}
    {L : β → Set (Fin (batch G) → 𝓞 E)} [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    {tag : β → Sector} {t : Tree β Unit} {size w : ℝ} {ok : Prop}
    {n : Z → ℕ} {d : β → Z → ℕ}
    (hg : 4 ≤ log G) (hd : depth t ≤ D) (hj : Centered (radius G) (rootSector t))
    (system : UniformRing P S R G)
    (q : Aligned S (Erdos366.SiteGate.offset G) (rootSector t) n tag d t) (a : Labels A M L d)
    (vol : ∑ i, log (Nat.card ↥(L i)) = (batch G:ℝ)*finrank ℚ E*w)
    (pkg : Billed A D M L Erdos366.ShadowAngles.ambient t tag size ok) :
    LowerTable P S R A D M L Erdos366.ShadowAngles.ambient t tag size n w := by
  obtain ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,fit,run,_⟩ := pkg
  refine ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,fit,?_⟩
  intro place model agreed Γ
  let g := fun l (a : ↥(L l)) (ij : Fin (batch G) × Index E) =>
      (frame E).symm ((M l).mulVec a.val ij.1) ij.2
  obtain ⟨y,hy⟩ := finite_bounds g
  have hx := tagged_inputs q.2.1 g hy
  obtain ⟨_,lc,hz,sup⟩ := raw_floor model.series tag g t
  have run0 := (run Γ (fun _ => id) lc sup).1
  obtain ⟨k,b,Δ,st,wit,lit,im⟩ :=
    single_install (model_limit model) A M hg hd hj q.2.2.1 hx la lc sup (.inl hz) run0
  refine ⟨k,b,Δ,st,wit,lit,im,?_⟩
  intro B c hc len hb hi lim h hh top C ready
  have sys : Arithmetic model.series S G R (rootSector t) A := by
    rw [centred_strip hj]
    exact system place model agreed _ _ _ A
  exact installed_lower sys q a vol im hc len hb hi lim hh top ready

end
end Erdos366.AlignGate
