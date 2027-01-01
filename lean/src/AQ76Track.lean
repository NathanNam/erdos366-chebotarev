import AQ76Piece

namespace Erdos366.CascadeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open scoped Classical
open Filter

variable {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {A : Env X} {I B C D J K : Sector} {p q : Plan} {H S s Y Z : ℝ}
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {F M : Law ι} {x y z : X → Vec ι}
variable {R : α → Type} [∀ i, Finite (R i)] [∀ i, AddCommGroup (R i)]
def Tracks (W : World T) (p q : Plan) (I J K : Sector)
    (v z : X → Vec ι) (h : ℝ) (w : W.Val (fun _ => Full p q X ι))
    (ρ : ∀ i, Vec ι →+ R i) (f : ∀ i, R i →+ R i →+ G i) (φ : ∀ i, Vec ι →+ G i) :=
  let first := image W (prior p (prior q w)) ρ v
  let leaf := image W (prior p (prior q w)) ρ z
  let a := image W (prior q w) ρ output
  let b := image W w φ output
  (∃ z₁, Piece W I J h first z₁) ∧
  ∀ z₁, Piece W I J h first z₁ →
    W.At (up h) (a-z₁) ∧
    (∃ z₂, Piece W I K (h/3) (mix W f z₁ leaf) z₂) ∧
    ∀ z₂, Piece W I K (h/3) (mix W f z₁ leaf) z₂ → W.At (up (h/3)) (b-z₂)

theorem chain (hp : Ready p I J Y S H) (hq : Ready q I K Z S H)
    (hH : 0 ≤ H) (hs : 0 ≤ s) (d : D ≤ I) (g : Shares J D K)
    (tx : A.Typed I x) (tz : A.Typed D z)
    {w : W.Val (fun _ => Full p q X ι)}
    (hw : W.Sees (joined T p q A J K x (feed p M z) H s) w)
    (ρ : ∀ i, Vec ι →+ R i) (f : ∀ i, R i →+ R i →+ G i) (φ : ∀ i, Vec ι →+ G i)
    (hf : ∀ i a b, f i (ρ i a) (ρ i b) = φ i (M a b)) :
    Tracks W p q I J K x z (s*H) w ρ f φ := by
  obtain ⟨h₁,h₂⟩ := pullback hw
  obtain ⟨ta,_,ex,hx⟩ := image_pair hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hH hs tx
    (prior q w) h₁ ρ
  have tb := third h₁.assigns ρ tz
  refine ⟨ex,?_⟩
  intro z₁ hz₁
  have e := hx z₁ hz₁.1.typed hz₁.2
  refine ⟨e,targets (retained hp) d (retained hq) f hz₁.1 tb,?_⟩
  intro z₂ hz₂
  have hh := mul_nonneg hs hH
  have m : min (s*H/3) (s*H) = s*H/3 := min_eq_left (by linarith)
  have ha := (World.has_tap.mp ta).2
  have hb := (World.has_tap.mp tb).2
  have er := e.neg
  rw [neg_sub] at er
  have done₂ := Nested.gate hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hH hs (feed_typed M hp d tz)
    w h₂ φ f (retained hp) d g hh hz₁.1.typed ta.typed tb.typed tb.typed
    (World.has_tap.mp hz₁.1).2 ha hb hb er (by rw [sub_self]; exact World.at_zero)
    (.of_forall fun i _ => hf i _ _) z₂ hz₂.1.typed
    ⟨0,by rw [up_zero,m]; exact hz₂.2⟩
  rw [m] at done₂
  exact done₂

end
end Erdos366.CascadeGate
