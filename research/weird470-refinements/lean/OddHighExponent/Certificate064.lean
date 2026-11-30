import OddHighExponent.Certificate063

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible6 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) (E (P D D) (E (P D D) D)))) (S (State.power 13 14 17 1 4) chunk204)) D) (E (P (P (P D (E (P (P D (E D (E (P D D) D))) D) (E (P (P D (E (P D D) D)) D) D))) (E (P (P (P D (E (P D D) (E (P D D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 39 D) (E (J 41 D) D))) (E (J 43 D) (E (J 45 D) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 41 (P D (E D D))) D)) (E (J 47 D) D)) D) D) D))) D) (E (P (P (P (P (P D (E (P D (E D D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 43 D) D)) (E (J 49 D) D)) D) D) D)) D) D))) (E (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (P D (E (J 33 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 45 D) D)) (E (J 49 D) D)) D) D) D)) D) D)) D))) D) (E (P (P (P D (E (P (P D (E D D)) D) D)) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 39 D) D)) (E (J 43 D) D)) D) D) D)) D) D)) D)) D) (E (P D D) D))))) (S (State.power 1 1 11 1 5) chunk226)) D) (S (State.power 1 1 7 1 5) chunk352)) (S (State.power 1 1 5 1 5) chunk471))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible6 : (State.search 1 1 5 6).Closed :=
  checkCertificate_sound cert_no_admissible6 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible7 : Certificate := (P (P (P (P (S (State.search 1 1 13 7) chunk473) (E (S (State.search 11 12 13 6) chunk488) (E (S (State.search 121 133 13 6) chunk489) (E (P (P D D) (E (P (P D (E (P D (E (J 99 D) D)) D)) D) D)) D)))) D) (E (P (S (State.search 7 8 11 6) chunk505) D) (S (State.power 1 1 7 2 6) chunk506))) (S (State.power 1 1 5 1 6) chunk509))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible7 : (State.search 1 1 5 7).Closed :=
  checkCertificate_sound cert_no_admissible7 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible8 : Certificate := (S (State.search 1 1 5 8) chunk510)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible8 : (State.search 1 1 5 8).Closed :=
  checkCertificate_sound cert_no_admissible8 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible9 : Certificate := (P (P (P D D) (E (P (P D (E (J 13 D) D)) D) D)) (E (J 7 (P (P D (E (J 53 D) D)) D)) (E (J 13 D) (E (J 13 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible9 : (State.search 1 1 5 9).Closed :=
  checkCertificate_sound cert_no_admissible9 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible10 : Certificate := (P D (E (J 7 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible10 : (State.search 1 1 5 10).Closed :=
  checkCertificate_sound cert_no_admissible10 _ (by decide +kernel)

end OddHighExponent
