import SK1529Scope
import SK1507End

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


section

open scoped BigOperators
open Global366.GainLink.Packet

set_option maxHeartbeats 4400000

set_option maxRecDepth 20000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))

def grid1498Wide (i : Fin (G-1)) : Matrix (Alphabet d) (Alphabet d) (𝓞 E) :=
  past1497 1 (fun m : Move1493Wide d G cap => reorder1498 d m.M) t i.val

omit [IsGalois ℚ E] in
theorem gridBij1498Wide (i : Fin (G-1)) : Function.Bijective (grid1498Wide d t i).mulVec := by
  unfold grid1498Wide
  rcases pastCases1497 (1 : Matrix (Alphabet d) (Alphabet d) (𝓞 E))
    (fun m : Move1493Wide d G cap => reorder1498 d m.M) t i.val with h|⟨m,h⟩
  · rw [h, ← orderIdentity1498 d]
    exact reorderBij1498 d _ (reserveBij187 d)
  · rw [h]
    exact reorderBij1498 d m.M m.basis

def prime1498Wide (a : Array1497Wide d p₀ t W) : Array1497Wide d p₀ t W where
  p := { a.p with
    mix := Matrix.of (fun i j => ∏ k, grid1498Wide d t k (a.word i k) (a.word j k))
    unimodular := tensorBij1498 a.word _ (gridBij1498Wide d t) }
  word := a.word
  width := a.width
  top := a.top

end

section

open scoped BigOperators
open Global366.GainLink.Packet

set_option maxHeartbeats 4400000

set_option maxRecDepth 20000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))

variable (x₀ : Move1493Wide d G cap) (hx : (x₀::t).length < G)
  (q : Array1497Wide d p₀ t W) (r : Array1497Wide d p₀ (x₀::t) W)

def vacant1498Wide (hx : (x₀::t).length < G) : Fin (G-1) :=
  ⟨t.length,by simp only [List.length_cons] at hx; omega⟩

def depth1498Wide (a : Array1497Wide d p₀ t W) (h : Fin (Count d) → ℝ)
    (z : Fin a.p.A × Alphabet d) : ℝ :=
  a.p.floor z.1 + h ((reserveOrder187 d).symm z.2)

omit [IsGalois ℚ E] in
theorem matched1498Wide (hx : (x₀::t).length < G) :
    let j := vacant1498Wide d t x₀ hx
    let D := Part1498 (Alphabet d) j
    let U := reorder1498 d x₀.M
    let g := within1498 j (grid1498Wide d t) U
    ∃ (e : Fin q.p.A × Alphabet d ≃ Alphabet d × D)
      (f : Fin r.p.A × Alphabet d ≃ Alphabet d × D),
      (∀ z, (e z).1 = q.word z.1 j) ∧ (∀ z, (f z).1 = z.2) ∧
      (∀ i, depth1498Wide d p₀ t q x₀.h (e.symm i) =
        depth1498Wide d p₀ (x₀::t) r 0 (f.symm i)) ∧
      reads1498 (XZ d (prime1498Wide d p₀ t q).p) x₀.M (reserveOrder187 d).symm e g ∧
      reads1498 (XZ d (prime1498Wide d p₀ (x₀::t) r).p) (reserveRows187 d) (reserveOrder187 d).symm f g := by
  intro j D U g
  obtain ⟨hj,hu,hs⟩ := pastInsert1497 (1 : Matrix (Alphabet d) (Alphabet d) (𝓞 E))
    (fun m : Move1493Wide d G cap => reorder1498 d m.M) t x₀
  obtain ⟨e,he,h₀⟩ := fiber1498 q.word j (grid1498Wide d t) U hj
  obtain ⟨f,hf,h₁⟩ := after1498 r.word j (grid1498Wide d t) (grid1498Wide d (x₀::t)) U hu
    (fun i hi => hs i.val (fun h => hi (Fin.ext h)))
  refine ⟨e,f,fun z => (he z).1,fun z => (hf z).1,?_,?_,?_⟩
  · intro i
    obtain ⟨hz,hm,ht⟩ := pastInsert1497 (0 : Alphabet d → ℝ)
      (fun x : Move1493Wide d G cap => x.h ∘ (reserveOrder187 d).symm) t x₀
    have h := timing1498 q.word r.word j e f he hf (levels1497Wide d t) (levels1497Wide d (x₀::t))
      (x₀.h ∘ (reserveOrder187 d).symm) hz hm
      (fun k hk => ht k.val (fun h => hk (Fin.ext h))) i
    simp only [depth1498Wide,q.top,r.top,Pi.zero_apply,add_zero,add_assoc]
    exact congrArg ((G:ℝ)^6 + ·) h
  · exact block1498 _ _ _ _ _ h₀
  · rw [← orderIdentity1498 d] at h₁
    exact block1498 _ _ _ _ _ h₁

end

section

open scoped BigOperators
open Global366.GainLink.Packet

set_option maxHeartbeats 4400000

set_option maxRecDepth 20000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))

variable (x₀ : Move1493Wide d G cap) (hx : (x₀::t).length < G)
  (q : Array1497Wide d p₀ t W) (r : Array1497Wide d p₀ (x₀::t) W)

variable (sys : WindowPrice.System E) (pr : Finset Nat.Primes)

def tensorBill1500Wide {J : Type} [Fintype J]
    (e : Fin q.p.A × Alphabet d ≃ Alphabet d × J) (g : J → J → 𝓞 E)
    (u : Alphabet d × J → ℝ) (l : ℕ) (i : Alphabet d) :=
  raw1500 d (prime1498Wide d p₀ t q).p e g sys pr l u i

omit [IsGalois ℚ E] in
theorem twoPrices1500Wide (hx : (x₀::t).length < G) :
    let j := vacant1498Wide d t x₀ hx
    let D := Part1498 (Alphabet d) j
    let g := within1498 j (grid1498Wide d t) (reorder1498 d x₀.M)
    let a := asFactors1497Wide d p₀ pr t (prime1498Wide d p₀ t q)
    let b := asFactors1497Wide d p₀ pr (x₀::t) (prime1498Wide d p₀ (x₀::t) r)
    ∃ (e : Fin q.p.A × Alphabet d ≃ Alphabet d × D)
      (f : Fin r.p.A × Alphabet d ≃ Alphabet d × D)
      (u : Alphabet d × D → ℝ),
      (∀ z, (e z).1 = q.word z.1 j) ∧ (∀ z, (f z).1 = z.2) ∧
      (∀ z, u z = depth1498Wide d p₀ t q x₀.h (e.symm z) ∧
        u z = depth1498Wide d p₀ (x₀::t) r 0 (f.symm z)) ∧
      ∀ l : ℕ,
        price1493 d sys pr a x₀.M x₀.h l =
          (∑ i, tensorBill1500Wide d p₀ t q sys pr e g u l i) - (Count d:ℝ) * prefix1500 E pr l G ∧
        price1493 d sys pr b (reserveRows187 d) 0 l =
          (∑ i, tensorBill1500Wide d p₀ (x₀::t) r sys pr f g u l i) -
            (Count d:ℝ) * prefix1500 E pr l G := by
  intro j D g a b
  obtain ⟨e,f,h₀,h₁,ht,ha,hb⟩ := matched1498Wide d p₀ t x₀ q r hx
  let u := fun z => depth1498Wide d p₀ t q x₀.h (e.symm z)
  refine ⟨e,f,u,h₀,h₁,fun z => ⟨rfl,ht z⟩,?_⟩
  intro l
  constructor
  · exact decompose1500 d a.p e g x₀.M x₀.h sys pr l ha
  · have h : u = atDepth1499 d b.p f 0 := funext ht
    rw [h]
    exact decompose1500 d b.p f g (reserveRows187 d) 0 sys pr l hb

end

section

open scoped BigOperators
open Global366.GainLink.Packet

set_option maxHeartbeats 4400000

set_option maxRecDepth 20000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))

variable (x₀ : Move1493Wide d G cap) (hx : (x₀::t).length < G)
  (q : Array1497Wide d p₀ t W) (r : Array1497Wide d p₀ (x₀::t) W)

variable (sys : WindowPrice.System E) (pr : Finset Nat.Primes)

omit [IsGalois ℚ E] in
theorem localToPlan1500Wide (hx : (x₀::t).length < G) :
    let j := vacant1498Wide d t x₀ hx
    let D := Part1498 (Alphabet d) j
    let g := within1498 j (grid1498Wide d t) (reorder1498 d x₀.M)
    let a := asFactors1497Wide d p₀ pr t (prime1498Wide d p₀ t q)
    let b := asFactors1497Wide d p₀ pr (x₀::t) (prime1498Wide d p₀ (x₀::t) r)
    ∃ (e : Fin q.p.A × Alphabet d ≃ Alphabet d × D)
      (f : Fin r.p.A × Alphabet d ≃ Alphabet d × D)
      (u : Alphabet d × D → ℝ),
      (∀ z, (e z).1 = q.word z.1 j) ∧ (∀ z, (f z).1 = z.2) ∧
      (∀ z, u z = depth1498Wide d p₀ t q x₀.h (e.symm z) ∧
        u z = depth1498Wide d p₀ (x₀::t) r 0 (f.symm z)) ∧
      ∀ {v : FinPlace E} (lab : ScaledModel v 0) (C : ℝ) (D₀ m s k : ℕ),
      (∀ l : Fin (G^40), ∀ i : Alphabet d,
        close1495 lab C D₀ m s k G
          (tensorBill1500Wide d p₀ t q sys pr e g u (l.val+1) i)
          (tensorBill1500Wide d p₀ (x₀::t) r sys pr f g u (l.val+1) i)) →
        priced1495 d sys pr a b x₀.M x₀.h lab C D₀ m s k := by
  intro j D g a b
  obtain ⟨e,f,u,he,hf,hu,h⟩ := twoPrices1500Wide d p₀ t x₀ q r sys pr hx
  refine ⟨e,f,u,he,hf,hu,?_⟩
  intro v lab C D₀ m s k hj l
  exact ⟨_,_,_,hj l,(h (l.val+1)).1,(h (l.val+1)).2⟩

end

section

open scoped BigOperators
open Global366.GainLink.Packet

set_option maxHeartbeats 4400000

set_option maxRecDepth 20000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))

variable (x₀ : Move1493Wide d G cap) (hx : (x₀::t).length < G)
  (q : Array1497Wide d p₀ t W) (r : Array1497Wide d p₀ (x₀::t) W)

omit [IsGalois ℚ E] in
theorem matched1507Wide (hx : (x₀::t).length < G) :
    let j := vacant1498Wide d t x₀ hx
    let D := Part1498 (Alphabet d) j
    let U := reorder1498 d x₀.M
    let g := within1498 j (grid1498Wide d t) U
    ∃ (e : Fin q.p.A × Alphabet d ≃ Alphabet d × D)
      (f : Fin r.p.A × Alphabet d ≃ Alphabet d × D),
      (∀ z, (e z).1 = q.word z.1 j ∧ (∀ i, (e z).2.1 i = q.word z.1 i.val) ∧
        (e z).2.2 = z.2) ∧
      (∀ z, (f z).1 = z.2 ∧ (∀ i, (f z).2.1 i = r.word z.1 i.val) ∧
        (f z).2.2 = r.word z.1 j) ∧
      (∀ i, depth1498Wide d p₀ t q x₀.h (e.symm i) =
        depth1498Wide d p₀ (x₀::t) r 0 (f.symm i)) ∧
      reads1498 (XZ d (prime1498Wide d p₀ t q).p) x₀.M (reserveOrder187 d).symm e g ∧
      reads1498 (XZ d (prime1498Wide d p₀ (x₀::t) r).p) (reserveRows187 d) (reserveOrder187 d).symm f g := by
  intro j D U g
  obtain ⟨hj,hu,hs⟩ := pastInsert1497 (1 : Matrix (Alphabet d) (Alphabet d) (𝓞 E))
    (fun m : Move1493Wide d G cap => reorder1498 d m.M) t x₀
  obtain ⟨e,he,h₀⟩ := fiber1498 q.word j (grid1498Wide d t) U hj
  obtain ⟨f,hf,h₁⟩ := after1498 r.word j (grid1498Wide d t) (grid1498Wide d (x₀::t)) U hu
    (fun i hi => hs i.val (fun h => hi (Fin.ext h)))
  refine ⟨e,f,he,hf,?_,?_,?_⟩
  · intro i
    obtain ⟨hz,hm,ht⟩ := pastInsert1497 (0 : Alphabet d → ℝ)
      (fun x : Move1493Wide d G cap => x.h ∘ (reserveOrder187 d).symm) t x₀
    have h := timing1498 q.word r.word j e f he hf (levels1497Wide d t) (levels1497Wide d (x₀::t))
      (x₀.h ∘ (reserveOrder187 d).symm) hz hm
      (fun k hk => ht k.val (fun h => hk (Fin.ext h))) i
    simp only [depth1498Wide,q.top,r.top,Pi.zero_apply,add_zero,add_assoc]
    exact congrArg ((G:ℝ)^6 + ·) h
  · exact block1498 _ _ _ _ _ h₀
  · rw [← orderIdentity1498 d] at h₁
    exact block1498 _ _ _ _ _ h₁

end

section

open scoped BigOperators
open Global366.GainLink.Packet Erdos366.LinearGate

set_option maxHeartbeats 650000

set_option maxRecDepth 20000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
  (x₀ : Move1493Wide d G cap) (q : Array1497Wide d p₀ t W)

omit [IsGalois ℚ E] in
theorem bounded1507Wide (hp : 0 < cap) (hg : 0 < G)
    (hG : (G:ℝ)^6 + (G:ℝ)*cap ≤ testTop G) (z : Fin q.p.A × Alphabet d) :
    0 ≤ depth1498Wide d p₀ t q x₀.h z ∧ depth1498Wide d p₀ t q x₀.h z ≤ testTop G := by
  have h (i : Fin (G-1)) := levelsRange1497Wide d t hp i (q.word z.1 i)
  have hx := x₀.range ((reserveOrder187 d).symm z.2)
  rw [depth1498Wide, q.top, add_assoc]
  refine ⟨add_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun i _ => (h i).1) hx.1), ?_⟩
  refine (add_le_add le_rfl (add_le_add (Finset.sum_le_sum fun i _ => (h i).2) hx.2)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (show 1 ≤ G from hg), Nat.cast_one, sub_mul, one_mul, sub_add_cancel]
  exact hG

end

section

open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Erdos366.PacketFamily

set_option maxHeartbeats 4800000

set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.UniformStep Erdos366.MarkerFee Erdos366.BillIdentity
open scoped BigOperators NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
  


open Module Erdos366.LinearGate Erdos366.ReturnGate Erdos366.RestoreGate
open Erdos366.ShadowHeight Erdos366.WidthRange Erdos366.ShadowProduct
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate OAI.NumberTheory.Beal.Profile

open Global366.GainLink.Packet

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
  (x₀ : Move1493Wide d G cap)
  (q : Array1497Wide d p₀ t W) (r : Array1497Wide d p₀ (x₀::t) W)
  (A : Fin q.p.A → Alphabet d → Cell1504 G δ tag I tree)
  (B : Fin r.p.A → Alphabet d → Cell1504 G δ tag I tree)

def assigned1507Wide : Array1497Wide d p₀ t W where
  p := populated1505 d q.p A
  word := q.word
  width := q.width
  top := q.top

def active1507Wide : Array1497Wide d p₀ t W := prime1498Wide d p₀ t (assigned1507Wide d p₀ t q A)

variable (pr : Finset Nat.Primes) (C : ℝ) (m s k : ℕ)

def aligned1507Wide (hx : (x₀::t).length < G) : Prop :=
  let j := vacant1498Wide d t x₀ hx
  let J := Part1498 (Alphabet d) j
  ∀ (e : Fin q.p.A × Alphabet d ≃ Alphabet d × J)
    (f : Fin r.p.A × Alphabet d ≃ Alphabet d × J),
    (∀ z, (e z).1 = q.word z.1 j ∧ (∀ i, (e z).2.1 i = q.word z.1 i.val) ∧ (e z).2.2 = z.2) →
    (∀ z, (f z).1 = z.2 ∧ (∀ i, (f z).2.1 i = r.word z.1 i.val) ∧ (f z).2.2 = r.word z.1 j) →
    ∀ i, linked1506 d pr C m s k (prime1498Wide d p₀ t q).p (prime1498Wide d p₀ (x₀::t) r).p A B e f i

omit [IsGalois ℚ E] in
theorem exchange1507Wide {v : FinPlace E} {Z : ScaledModel v 0}
    {sys : WindowPrice.System E} (repr : Represents sys Z) {D : ℕ}
    (ready : Erdos366.ShadowGate.Ready D (finrank ℚ E) G 2)
    (ht : Ordered I tree) (lab : labels tag tree) (hd : depth tree ≤ D)
    (centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector tree))
    (hp : 0 < cap) (hG : (G:ℝ)^6 + (G:ℝ)*cap ≤ testTop G)
    (hx : (x₀::t).length < G)
    (a : aligned1507Wide d p₀ t x₀ q r A B pr C m s k hx) :
    priced1495 d sys pr (asFactors1497Wide d p₀ pr t (active1507Wide d p₀ t q A))
      (asFactors1497Wide d p₀ pr (x₀::t) (active1507Wide d p₀ (x₀::t) r B))
      x₀.M x₀.h Z C D m s k := by
  let Q := assigned1507Wide d p₀ t q A
  let R := assigned1507Wide d p₀ (x₀::t) r B
  let j := vacant1498Wide d t x₀ hx
  let g := within1498 j (grid1498Wide d t) (reorder1498 d x₀.M)
  obtain ⟨e,f,he,hf,hh,ha,hb⟩ := matched1507Wide d p₀ t x₀ Q R hx
  let u := fun z => depth1498Wide d p₀ t Q x₀.h (e.symm z)
  have ub : u = atDepth1499 d (prime1498Wide d p₀ (x₀::t) R).p f 0 := funext hh
  intro l
  refine ⟨tensorBill1500Wide d p₀ t Q sys pr e g u (l.val+1),
          tensorBill1500Wide d p₀ (x₀::t) R sys pr f g u (l.val+1),
          (Count d:ℝ) * prefix1500 E pr (l.val+1) G,?_,?_,?_⟩
  · intro i
    let : Nonempty (Part1498 (Alphabet d) j) := ⟨(fun _ => i,i)⟩
    exact readWalk1506 d pr C m s k (prime1498Wide d p₀ t q).p (prime1498Wide d p₀ (x₀::t) r).p
      A B e f i repr ready ht lab hd centered (a e f he hf i) g u (l.val+1) (fun b =>
        bounded1507Wide d p₀ t x₀ Q hp (by omega) hG (e.symm (i,b)))
  · exact decompose1500 d (prime1498Wide d p₀ t Q).p e g x₀.M x₀.h sys pr (l.val+1) ha
  · rw [ub]
    exact decompose1500 d (prime1498Wide d p₀ (x₀::t) R).p f g (reserveRows187 d) 0 sys pr
      (l.val+1) hb

end

section

open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Erdos366.PacketFamily

set_option maxHeartbeats 4800000

set_option maxRecDepth 16000

open Erdos366.SourceCost Erdos366.PacketCosts Erdos366.RunFactors
open Erdos366.RingGate Erdos366.ShadowField Erdos366.RawPacket Erdos366.ImageGate
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts


open Erdos366.UniformStep Erdos366.MarkerFee Erdos366.BillIdentity
open scoped BigOperators NumberField

variable {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
  


open Module Erdos366.LinearGate Erdos366.ReturnGate Erdos366.RestoreGate
open Erdos366.ShadowHeight Erdos366.WidthRange Erdos366.ShadowProduct
open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate OAI.NumberTheory.Beal.Profile

open Global366.GainLink.Packet

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (Q : Schedule1497Wide d p₀ cap G W)
  (A : ∀ t j, Fin (Q t j).p.A → Alphabet d → Cell1504 G δ tag I tree)
  (pr : Finset Nat.Primes) (C : ℝ) (m s k : ℕ)

def primed1507Wide : Schedule1497Wide d p₀ cap G W := fun t j =>
  active1507Wide d p₀ t (Q t j) (A t j)

omit [IsGalois ℚ E] in
theorem steps1507Wide {v : FinPlace E} {Z : ScaledModel v 0}
    {sys : WindowPrice.System E} (repr : Represents sys Z) {D : ℕ}
    (ready : Erdos366.ShadowGate.Ready D (finrank ℚ E) G 2)
    (ht : Ordered I tree) (lab : labels tag tree) (hd : depth tree ≤ D)
    (centered : Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector tree))
    (hp : 0 < cap) (hG : (G:ℝ)^6 + (G:ℝ)*cap ≤ testTop G)
    (a : ∀ (i : Move1493Wide d G cap) t (hx : (i::t).length < G) j,
      aligned1507Wide d p₀ t i (Q t i.j) (Q (i::t) j) (A t i.j) (A (i::t) j) pr C m s k hx) :
    stepBills1497Wide d sys p₀ pr cap Z C D m s k (primed1507Wide d p₀ Q A) := by
  intro i t hx j
  exact exchange1507Wide d p₀ t i (Q t i.j) (Q (i::t) j) (A t i.j) (A (i::t) j)
    pr C m s k repr ready ht lab hd centered hp hG hx (a i t hx j)

end


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.grid1498Wide
#print axioms Erdos366.Skeleton.Neutral.gridBij1498Wide
#print axioms Erdos366.Skeleton.Neutral.prime1498Wide
#print axioms Erdos366.Skeleton.Neutral.vacant1498Wide
#print axioms Erdos366.Skeleton.Neutral.depth1498Wide
#print axioms Erdos366.Skeleton.Neutral.matched1498Wide
#print axioms Erdos366.Skeleton.Neutral.tensorBill1500Wide
#print axioms Erdos366.Skeleton.Neutral.twoPrices1500Wide
#print axioms Erdos366.Skeleton.Neutral.localToPlan1500Wide
#print axioms Erdos366.Skeleton.Neutral.matched1507Wide
#print axioms Erdos366.Skeleton.Neutral.bounded1507Wide
#print axioms Erdos366.Skeleton.Neutral.assigned1507Wide
#print axioms Erdos366.Skeleton.Neutral.active1507Wide
#print axioms Erdos366.Skeleton.Neutral.aligned1507Wide
#print axioms Erdos366.Skeleton.Neutral.exchange1507Wide
#print axioms Erdos366.Skeleton.Neutral.primed1507Wide
#print axioms Erdos366.Skeleton.Neutral.steps1507Wide
