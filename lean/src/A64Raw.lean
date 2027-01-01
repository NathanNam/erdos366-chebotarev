module
public import L62TiltData
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
import all L62TiltData
import all RealModel
import all OAI.NumberTheory.Beal.Jets.FontaineWitt

namespace Erdos366.Action
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open OAI.NumberTheory.Beal.Jets WittVector
open Global366 Global366.Jet.L62
set_option autoImplicit false

public noncomputable def sendWitt (q : Nat.Primes) {B : Type} [CommRing B]
    (f : Tilt q →+* B) : (prism q).A →+* WittVector q.val B := WittVector.map f

public theorem send_bracket (q : Nat.Primes) {B : Type} [CommRing B]
    (f : Tilt q →+* B) (a : Tilt q) :
    sendWitt q f (bracket q a) = WittVector.teichmuller q.val (f a) :=
  WittVector.map_teichmuller q.val f a

end Erdos366.Action
