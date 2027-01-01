import SK1552Build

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


open Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange
open Erdos366.ShadowField Erdos366.PacketFamily Erdos366.RawPacket
open Erdos366.SourceCost Erdos366.RunFactors Erdos366.PacketCosts
open Erdos366.RingGate Erdos366.MomentProof Erdos366.ShadowHeight
open Real Module

variable {δ : 𝓞 E} {tag : L → Sector} {t : Tree L Unit}
  {I : Sector} {K : ℝ}

omit [IsGalois ℚ E] in
theorem seed1552 (ck : Control E K) (hg : 4 ≤ log G) (ht : Ordered I t) (lab : labels tag t)
    (M : L → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (hm : ∀ l i j (σ : E →+* ℂ), ‖σ (M l i j)‖ ≤ exp (3*(log G)^3))
    (U : L → Set (Fin (batch G) → 𝓞 E)) (w : L → ℝ)
    (hp : ∀ l, LogPrices E (w l) (log G) (U l)) (δ : 𝓞 E) :
    ∃ c : Cell1504 G δ tag I t, c.leaf.M = M ∧ c.leaf.L = U ∧
      (∀ V : ℝ, (∀ l, w l + 3*(log G)^3 ≤ V) → Sized V (toFrame1505 c)) ∧
      sharp1552 K c.leaf t c.out
    := by
  let fin : ∀ l, Fintype ↥(U l) := fun l => by
    haveI := (hp l).1
    exact Fintype.ofFinite _
  let ne : ∀ l, Nonempty ↥(U l) := fun l => Erdos366.SameGate.populated E (hp l)
  let X := ∀ l, ↥(U l)
  let A : Env X := background (fun l => ↥(U l)) tag
  let D : Erdos366.TwoCuts.Leaves E G tag A :=
    { M := M, L := U, fin := fin, ne := ne, a := fun l => w l + 3*(log G)^3, hm := hm,
      ha := fun l => (Erdos366.SameGate.letter_bound E (hp l)).1
      hl := fun l => (Erdos366.SameGate.letter_bound E (hp l)).2
      f := id, loc := fun _ _ _ h => h }
  have : Fintype X := by unfold X; infer_instance
  have : Nonempty X := ⟨fun l => (ne l).some⟩
  have free : Independent (fun _ : Unit => D) :=
    ⟨⟨fun _ _ h => congrFun h (),fun z => ⟨z (),rfl⟩⟩,fun _ _ _ h => h ()⟩
  obtain ⟨Y,fy,ny,B,j,b,out,hf,hc⟩ := build1552 D δ ck hg ht lab
  let c : Cell1504 G δ tag I t :=
    { X := X, A := A, leaf := D, Y := Y, B := B, back := j, body := b,
      out := out, valid := hf, free := free }
  refine ⟨c,rfl,rfl,?_,hc⟩
  intro V hv
  exact fun _ l z i σ => (D.hl l z i σ).trans (exp_le_exp.mpr (hv l))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.seed1552
