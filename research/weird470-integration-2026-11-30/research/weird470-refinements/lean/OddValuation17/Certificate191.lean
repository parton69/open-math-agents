import OddValuation17.Certificate190

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1528 : Certificate := (P (P (P (S (State.search 5 6 23 6) chunk1524) D) (E (P (P (P (P (S (State.search 95 120 29 5) chunk1526) D) D) (E (J 85 D) (E (J 101 D) D))) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 49 D) D)) (E (J 55 D) D)) D) D) (E (J 111 D) D)) D) D))) (E (J 19 (P (P (P (P (P (P (P (P (P (P (S (State.search 85 108 41 5) chunk1527) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) (E (J 147 D) D)) D) D) (E (J 189 D) D)) (E (J 211 D) D)) D) D) (E (J 351 D) D)) D) D) (E (J 2079 D) D))) D)) D) D) (E (J 59 (P (P (P (P (P (P (P D (E (J 349 D) D)) (E (J 403 D) D)) D) (E (J 609 D) D)) D) D) (E (J 5183 D) D))) (E (J 63 D) D))) (E (J 69 (P (P (P D D) (E (J 1437 D) D)) (E (J 3181 D) D))) (E (J 75 D) D))) D) D) (E (J 175 D) (E (J 259 D) D))) D)) (E (J 21 (P (P (P (P (P (P (P (P D (E (J 53 D) D)) D) D) (E (J 75 D) D)) (E (J 89 D) D)) D) D) (E (J 419 D) D))) (E (J 21 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1528 : (State.search 5 6 17 6).Closed :=
  checkCertificate_sound cert_chunk1528 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1529 : Certificate := (E (J 7 (P (P (P (P (S (State.search 5 6 17 6) chunk1528) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 65 (P D (E (J 5649 D) D))) D)) (E (J 67 (P D D)) D)) D) D) (E (J 79 D) D)) D) D) (E (J 97 D) D)) D) (E (J 119 D) D)) (E (J 139 D) D)) D) (E (J 217 D) D)) D) D)) (E (J 37 (P (P D (E (J 595 D) D)) D)) (E (J 37 D) (E (J 37 D) D))))) (E (J 53 (P (P (P (P (P (P (P D (E (J 281 D) D)) D) D) (E (J 477 D) D)) (E (J 647 D) D)) D) D)) (E (J 91 D) (E (J 97 D) (E (J 97 D) D))))) D)) (E (J 13 (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 59 D) D)) D) (E (J 69 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 67 D) D)) D) (E (J 81 D) D)) D) D) (E (J 143 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P D (E (J 141 D) D)) (E (J 167 D) D)) D) (E (J 297 D) D)) D) D)) D)) D) (E (J 45 D) (E (J 53 D) D))) (E (J 63 D) (E (J 81 D) D))) D)) (E (J 13 (P (P (P (P (P (P (P (P D (E (P D (E (J 2041 D) D)) D)) D) D) (E (J 41 D) D)) D) (E (J 65 D) D)) (E (J 109 D) (E (J 173 D) D))) D)) (E (J 13 (P (P (P (P D D) (E (J 73 D) D)) (E (J 129 D) D)) D)) (E (J 13 (P D D)) (E (J 13 D) (E (J 13 D) D)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1529 : (State.power 1 1 5 1 6).Closed :=
  checkCertificate_sound cert_chunk1529 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1530 : Certificate := (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (P (P (P D (E (P D (E (P D D) D)) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P D (E (P D (E (P (P D D) D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 37 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 55 D) D)) (E (J 61 D) D)) D) D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 53 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 103 D) D)) D)) D) D) (E (J 29 (P (P (P (P D (E (J 165 D) D)) D) D) (E (J 1039 D) D))) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 111 D) D)) D) D) (E (J 265 D) D)) D)) D) D) (E (J 35 (P D (E (J 5665 D) D))) D)) D) (E (J 53 D) (E (J 63 D) D))) (E (P D (E (J 65 D) D)) D))) D) (E (P (P D (E (P D (E (J 77 D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1530 : (State.search 11 12 13 7).Closed :=
  checkCertificate_sound cert_chunk1530 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1531 : Certificate := (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 33 D) D)) (E (J 37 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 43 D) D)) (E (J 47 D) D)) D) D) D)) D) (E (J 21 (P (P (P (P (P (P D D) (E (J 71 D) D)) (E (J 83 D) D)) D) D) (E (J 317 D) D))) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 67 D) D)) D)) D) D) (E (J 25 (P (P (P (P D D) (E (J 173 D) D)) (E (J 277 D) D)) D)) D)) D) (E (J 33 (P D D)) D)) (E (J 43 D) (E (J 49 D) D))) D) (E (P (P (P D (E (J 41 D) D)) (E (J 55 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1531 : (State.search 7 8 13 7).Closed :=
  checkCertificate_sound cert_chunk1531 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1532 : Certificate := (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P D (E (P (P D D) D) D)) D) D)) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (P (P D D) D) D)) D) D)) (E (P (P (P (P D D) (E (P (P (P D (E (P D (E (P D D) D)) D)) D) D) D)) D) (E (P (P (P (P (P D (E (P D (E (P (P D D) D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (P (P (P D (E (J 239 D) D)) D) D) D)) (E (J 33 (P (P D (E (J 501 D) D)) D)) D)) D) D) D)) D) D)) D)) D) (E (P D D) D))) (E (S (State.search 11 12 13 7) chunk1530) (E (P (P D D) (E (P (P D (E (P (P D D) (E (J 93 D) D)) D)) D) D)) D))) D) (E (P (P (S (State.search 7 8 13 7) chunk1531) (E (J 13 (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 671 D) D)) D)) D) D) (E (J 39 D) D)) D) (E (J 61 D) (E (J 75 D) D))) (E (J 99 D) (E (J 147 D) D))) D)) (E (J 15 (P (P (P D D) (E (J 119 D) D)) (E (J 409 D) D))) (E (J 15 D) D)))) D) (E (P (P (P (P (P D (E (P (P D D) (E (J 35 D) D)) D)) D) (E (J 15 (P (P (P D D) (E (J 89 D) D)) (E (J 191 D) D))) D)) (E (J 19 (P D D)) (E (J 23 D) D))) D) (E (P (P (P D (E (J 15 D) D)) (E (J 19 D) D)) D) (E (P D D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1532 : (State.search 1 1 7 8).Closed :=
  checkCertificate_sound cert_chunk1532 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible5 : Certificate := (P (S (State.search 1 1 7 5) chunk153) (E (J 7 (P (P (P (P (S (State.search 5 6 17 4) chunk206) D) (S (State.power 5 6 13 1 3) chunk243)) (E (J 53 (P (P (P (S (State.search 55 72 61 3) chunk276) (E (J 647 (P (P (P (P (P (P (P (P (S (State.search 3245 4320 665 2) chunk281) D) (E (J 32989 D) D)) (E (J 38869 D) D)) D) D) (E (J 84703 D) D)) D) D)) (E (J 793 D) (E (J 795 D) D)))) D) D)) (S (State.power 5 6 11 2 3) chunk309))) D)) (S (State.power 1 1 5 2 4) chunk504)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible5 : (State.search 1 1 5 5).Closed :=
  checkCertificate_sound cert_no_admissible5 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible6 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) (E (P D D) (E (P D D) D)))) (S (State.power 13 14 17 1 4) chunk505)) D) (S (State.power 1 1 13 2 5) chunk507))) (S (State.power 1 1 11 1 5) chunk556)) D) (S (State.power 1 1 7 1 5) chunk925)) (S (State.power 1 1 5 1 5) chunk1350))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible6 : (State.search 1 1 5 6).Closed :=
  checkCertificate_sound cert_no_admissible6 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible7 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) (E (P (P D D) (E (P (P D (E (P D D) (E (P (P D D) D) D))) D) (E (P (P (P D D) (E (P (P D D) D) D)) D) D))) (E (P (P D D) (E (P (P (P D D) (E (P (P D D) D) D)) D) D)) D))) D) (S (State.power 1 1 13 1 6) chunk1357)) (S (State.power 1 1 11 1 6) chunk1409)) D) (E (P (P (P (P (S (State.search 7 8 17 6) chunk1470) D) (S (State.power 7 8 13 1 5) chunk1495)) (S (State.power 7 8 11 1 5) chunk1506)) D) (E (P (P (S (State.search 49 57 13 6) chunk1510) (E (J 19 (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 183 D) D)) D) D)) (E (P (P (P D (E (J 231 D) D)) D) (E (J 423 D) D)) D)) D) (E (J 43 (P (P D (E (J 581 D) D)) D)) D)) D) D) (E (J 55 D) D)) (E (J 63 D) D)) D) D) (E (J 143 D) (E (J 195 D) D))) D)) (E (J 23 (P (P D D) D)) (E (J 23 D) D)))) D) (S (State.power 1 1 7 3 6) chunk1511)))) (S (State.power 1 1 5 1 6) chunk1529))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible7 : (State.search 1 1 5 7).Closed :=
  checkCertificate_sound cert_no_admissible7 _ (by decide +kernel)

end OddValuation17
