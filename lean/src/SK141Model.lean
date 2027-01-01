import SK140Cost

/-! A packet model for Spectral 8661–8733. The representation of the
background by a Cone test is a restriction to check, not a theorem. -/
namespace Erdos366.Skeleton.Calibration
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone Erdos366.LeafScale
open Erdos366.Skeleton.Depths
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 9200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

structure Piece (E L : Type) [Field E] [NumberField E] (G : ℕ)
    (out : Sector) (tag : L → Sector) where
  Ω : Type
  [finite : Fintype Ω]
  [some : Nonempty Ω]
  env : Env Ω
  leaf : L → Fin (batch G) → Ω → 𝓞 E
  ht : ∀ l b, env.Typed (tag l) (leaf l b)
  value : Fin (batch G) → Ω → 𝓞 E
  typed : ∀ b, env.Typed out (value b)
  taps : WindowPrice.Test E env
  only : taps.Taps

attribute [instance] Piece.finite Piece.some

abbrev Labels (E L : Type) [Field E] [NumberField E] := Finset (L × Gal(E/ℚ) × Band)

structure Plan (G : ℕ) where
  A : ℕ
  many : 0 < A
  out : Sector
  tag : L → Sector
  pkt : Fin A → Alphabet d → Piece E L G out tag
  mix : Matrix (Fin A) (Fin A) (𝓞 E)
  unimodular : Function.Bijective mix.mulVec
  width : Fin A → ℝ
  reserveWidth : Fin A → (Padded d ⊕ Coord n S) → ℝ
  floor : Fin A → ℝ
  κ₀ : ℝ
  pos : 0 < κ₀
  current : ↥d.positiveMass → Labels E L
  old : Fin A → Labels E L

variable (p : Plan d G)

def tapped (a : Fin p.A) (c : Alphabet d) : WindowPrice.Test E (p.pkt a c).env :=
  let t := p.pkt a c
  t.taps + (∑ b, WindowPrice.Test.tap ⟨.full p.out, t.value b, t.typed b, 0⟩ 0) +
    ∑ l, ∑ b, WindowPrice.Test.tap ⟨.full (p.tag l), t.leaf l b, t.ht l b, 0⟩ 0

def share (l : L) : ℝ := ((2:ℝ)^d.depth l)⁻¹

def expanded (l : L) (J : Band) (s : ℝ) (h : 0 < s) (G : ℕ) : Band :=
  let δ := Real.exp (-(Real.log G)^2)
  let u := share d l * s
  have hu : 0 < u := mul_pos (by unfold share; positivity) h
  have hj := J.pos
  ⟨u * J.lo * Real.exp (-δ), u * J.hi * Real.exp δ, by positivity,
   mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (mul_lt_mul_of_pos_left J.lt hu)
     (Real.exp_le_exp.mpr (neg_le_self (Real.exp_pos _).le))
     (mul_pos hu hj).le (Real.exp_pos _)⟩

def now (c : Alphabet d) : Labels E L :=
  Sum.elim (Sum.elim p.current (fun _ => ∅)) (fun _ => ∅) c

def windows (a : Fin p.A) (c : Alphabet d) (T : ℝ) (s : ℝ) (h : 0 < s)
    (U : Labels E L) : WindowPrice.Test E (p.pkt a c).env :=
  let t := p.pkt a c
  ∑ z ∈ U, ∑ b,
    let l := z.1
    let f := RingOfIntegers.mapRingHom z.2.1.toRingHom
    WindowPrice.Test.win
      (WindowPrice.Win.marker (p.tag l) (fun w => f (t.leaf l b w))
        (fun _ _ he => congrArg f (t.ht l b he))) (expanded d l z.2.2 s h G) T

variable {C : Type} [Fintype C] (j : C → Alphabet d)

abbrev Assign := ∀ i : Fin p.A × C, (p.pkt i.1 (j i.2)).Ω

def context : Env (Assign d p j) :=
  Env.pi (fun i : Fin p.A × C => (p.pkt i.1 (j i.2)).env)

def project (a : Fin p.A) (c : C) :
    WindowPrice.Test E (p.pkt a (j c)).env →+ WindowPrice.Test E (context d p j) :=
  WindowPrice.Test.pull (f := fun w => w (a,c)) (fun _ _ _ he => he (a,c))

def restrictTo : Readings E C G where
  A := p.A
  many := p.many
  Ω := Assign d p j
  env := context d p j
  out := p.out
  value a b c w := (p.pkt a (j c)).value b (w (a,c))
  typed a b c := fun _ _ he => (p.pkt a (j c)).typed b (he (a,c))
  mix := p.mix
  unimodular := p.unimodular
  width := p.width
  floor := p.floor
  background := ∑ a, ∑ c, project d p j a c (tapped d p a (j c))
  markers := ∑ a, ∑ c, project d p j a c
    (windows d p a (j c) ((G:ℝ)^300) p.κ₀ p.pos (now d p (j c)) +
      windows d p a (j c) ((G:ℝ)^300) 1 one_pos (p.old a))

abbrev XZ := restrictTo d p id
def onX : Padded d ⊕ Coord n S → Alphabet d :=
  Sum.elim Sum.inl (fun y => Sum.inr (Sum.inl y))

abbrev first := restrictTo d p (onX d)
abbrev spare := restrictTo d p (C := Padded d ⊕ Coord n S) (fun z => Sum.inr (Sum.inr z))

def own (a : Fin p.A) (i : ↥d.positiveMass) (T : ℝ) : WindowPrice.Test E (first d p).env :=
  let c : Padded d ⊕ Coord n S := Sum.inl (Sum.inl i)
  project d p (onX d) a c (windows d p a (onX d c) T p.κ₀ p.pos (p.current i))

def currentOnly (T : ℝ) : WindowPrice.Test E (first d p).env :=
  ∑ a, ∑ i, own d p a i T

end
end Erdos366.Skeleton.Calibration
