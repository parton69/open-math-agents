import OddValuation17.Certificate191

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible8 : Certificate := (P (S (State.search 1 1 7 8) chunk1532) (E (J 7 (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 33 D) D)) D) D) D)) D) (E (P (P (P (P (P D (E (J 49 D) D)) D) D) (E (J 85 D) D)) D) D)) (E (J 19 (P (P (P (P (P (P D (E (J 59 D) D)) (E (J 69 D) D)) D) D) (E (J 175 D) D)) D)) (E (J 21 D) D))) D) (E (J 31 D) (E (J 37 D) D))) (E (J 53 D) (E (J 91 D) (E (J 97 D) D)))) D)) (E (J 13 (P (P (P D (E (J 45 D) D)) (E (J 63 D) D)) D)) (E (J 13 (P D D)) (E (J 13 D) (E (J 13 D) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible8 : (State.search 1 1 5 8).Closed :=
  checkCertificate_sound cert_no_admissible8 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible9 : Certificate := (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P D (E (P D D) D)) (E (J 13 (P (P D (E (J 99 D) D)) D)) D)) D) (E (P D D) D))) (E (J 7 (P (P (P (P D D) (E (J 31 D) D)) (E (J 53 D) D)) D)) (E (J 13 D) (E (J 13 D) D))))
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

end OddValuation17
