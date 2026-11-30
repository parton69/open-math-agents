import OddValuation17.Certificate062

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk504 : Certificate := (E (J 13 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 25 31 37 4) chunk317) D) D) (S (State.power 25 31 31 1 3) chunk326)) (E (S (State.search 725 930 31 3) chunk334) (E (S (State.search 21025 27001 31 3) chunk338) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 505 D) D)) D) D) D)) D) D) (E (J 59 (P (P D D) (E (J 5993 D) D))) D)) D) (E (J 67 D) D)) (E (J 73 D) D)) D) (E (J 91 D) D)) D) D) (E (J 173 D) D)) D)))) D) D) (S (State.power 25 31 23 1 3) chunk359)) D) (E (J 45 (P (P (P (S (State.search 475 620 53 3) chunk375) D) D) (E (J 4463 D) D))) (E (J 53 (P (P (S (State.search 9025 11811 59 3) chunk382) D) D)) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 167 D) D)) D) D) (E (J 203 D) D)) (E (J 219 D) D)) D) (E (J 269 D) D)) D) D) (E (J 443 D) D)) (E (J 585 D) D)) D) D)) (E (J 53 D) D))))) (S (State.power 25 31 17 1 3) chunk405)) D)) (E (J 13 (P (P (P (P (P (P (P (P (S (State.search 125 156 31 4) chunk425) (S (State.power 125 156 29 1 3) chunk434)) D) D) (S (State.power 125 156 23 1 3) chunk444)) D) (S (State.power 125 156 19 1 3) chunk460)) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2125 2808 149 3) chunk462) D) D) D) D) (E (J 551 D) D)) (E (J 583 D) D)) D) D) (E (J 725 D) D)) D) (E (J 877 D) D)) D) D) D) D) D) D) (E (J 5855 D) D)) D)) (E (J 173 D) (E (J 179 D) (E (J 179 D) D))))) D)) (S (State.power 1 1 5 4 4) chunk503)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk504 : (State.power 1 1 5 2 4).Closed :=
  checkCertificate_sound cert_chunk504 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk505 : Certificate := (E (P (P (P D (E D (E (P D D) (E (P D D) D)))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E D (E (J 33 D) (E (J 33 D) D)))) (E (J 35 D) (E (J 35 D) (E (J 35 D) D)))) D) D) (E (P (P (P (P D (E (J 33 D) (E (J 35 D) D))) (E (J 37 D) (E (J 39 D) D))) D) D) (E (P (P (P (P D (E (J 35 D) D)) (E (J 37 D) D)) D) D) D)))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 35 D) (E (J 37 D) D))) (E (J 37 D) (E (J 39 D) D))) D) D) (E (P (P (P (P (P D D) (E (J 37 D) D)) (E (J 41 D) D)) D) D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 35 D) D)) (E (J 39 D) D)) D) D) D)) D) D)))) (E (P (P (P D (E (P D D) (E (P D D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 35 D) (E (J 37 D) D))) (E (J 39 D) (E (J 41 D) D))) D) D) (E (P (P (P (P (P D D) (E (J 39 D) D)) (E (J 41 D) D)) D) D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 39 D) D)) (E (J 43 D) D)) D) D) D)) D) D))) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 37 D) D)) (E (J 39 D) D)) D) D) D)) D) (E (P D D) D))) (E (P D (E (P D D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk505 : (State.power 13 14 17 1 4).Closed :=
  checkCertificate_sound cert_chunk505 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk506 : Certificate := (E (P (P (P D (E (P D D) (E (P D D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 39 D) (E (J 41 D) D))) (E (J 43 D) (E (J 45 D) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 41 (P D (E D D))) D)) (E (J 47 D) D)) D) D) D))) D) (E (P (P (P (P (P D (E (P D (E D D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 43 D) D)) (E (J 49 D) D)) D) D) D)) D) (E (P D D) D)))) (E (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (P D (E (J 33 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 45 D) D)) (E (J 49 D) D)) D) D) D)) D) (E (P (P D (E (P D D) D)) D) D))) (E (P (P D D) (E (P (P D (E (P D D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk506 : (State.power 169 183 17 1 4).Closed :=
  checkCertificate_sound cert_chunk506 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk507 : Certificate := (E (P (P (P D (E (P (P D (E D (E (P D D) D))) D) (E (P (P D (E (P D D) D)) D) D))) (S (State.power 169 183 17 1 4) chunk506)) D) (E (P (P (P D (E (P (P D (E D D)) D) (E (P D D) D))) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 39 D) D)) (E (J 43 D) D)) D) D) (E (P D D) D))) D) (E (P (P (P D D) (E (P (P D D) D) D)) D) D))) (E (P (P D D) (E (P (P (P D D) (E (P (P (P D (E (J 51 D) D)) D) D) D)) D) D)) D))) D) (E (P (P (P D (E (P (P D (E D D)) D) D)) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 39 D) D)) (E (J 43 D) D)) D) D) D)) D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk507 : (State.power 1 1 13 2 5).Closed :=
  checkCertificate_sound cert_chunk507 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk508 : Certificate := (E (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) (E (P (P (P D D) D) (E (J 41 D) (E (J 43 D) D))) (E (P (P (P D D) D) (E (J 43 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 43 D) (E (J 45 D) D))) D) (E (J 49 D) (E (J 51 D) D))) D) D) (E (J 65 D) (E (J 69 D) D))) (E (J 75 D) (E (J 83 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 47 D) D)) D) (E (J 53 D) D)) D) D) (E (J 73 D) D)) (E (J 87 D) D)) D) D) D))) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 41 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 49 D) D)) D) D) (E (J 65 D) D)) (E (J 77 D) D)) D) D) D)) D) (E (P D D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk508 : (State.power 187 216 19 2 3).Closed :=
  checkCertificate_sound cert_chunk508 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk509 : Certificate := (E (P (P (P (P (P (P D (E D (E (P D D) (E (P D D) D)))) (E (P (P D D) (E (J 37 D) (E (J 39 D) (E (J 39 D) D)))) (E (P (P D D) (E (J 39 D) (E (J 41 D) D))) (E (P (P D D) (E (J 39 D) D)) D)))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 43 D) (E (J 45 D) (E (J 45 D) D)))) D) D) (E (J 55 D) (E (J 59 D) (E (J 59 D) D)))) (E (J 63 D) (E (J 67 D) (E (J 69 D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P D (E D (E (J 43 D) D))) D) (E (J 47 D) (E (J 49 D) D))) D) D) (E (J 61 D) (E (J 65 D) D))) (E (J 71 D) (E (J 77 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 47 D) D)) D) D) (E (J 61 D) D)) (E (J 71 D) D)) D) D) D)))) D) (S (State.power 187 216 19 2 3) chunk508))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk509 : (State.power 187 216 19 1 3).Closed :=
  checkCertificate_sound cert_chunk509 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk510 : Certificate := (E (P (P (P (P (P (P D (E (P D D) (E (P (P D D) D) D))) (E (P (P (P D D) D) (E (J 43 D) (E (J 45 D) D))) (E (P (P (P D D) D) (E (J 45 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 45 D) (E (J 45 D) D))) D) (E (J 51 D) (E (J 53 D) D))) D) D) (E (J 67 D) (E (J 73 D) D))) (E (J 79 D) (E (J 87 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 49 D) D)) D) (E (J 55 D) D)) D) D) (E (J 77 D) D)) (E (J 93 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 39 D) D)) D) D) (E (J 47 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 47 D) D)) (E (J 51 D) D)) D) (E (J 57 D) D)) D) D) (E (J 83 D) D)) (E (J 101 D) D)) D) D) D)) D) (E (P D D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk510 : (State.power 3179 3684 19 1 3).Closed :=
  checkCertificate_sound cert_chunk510 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk511 : Certificate := (P (P (P D D) (E (P (P D (E (P D D) (E (P (P D D) D) (E (P (P D D) D) D)))) D) (E (P (P D (E (P (P D D) D) (E (P (P D D) D) D))) D) (E (P (P D (E (P (P D D) D) D)) D) D)))) (E (P (P (P (P D D) (E (P (P D D) D) (E (P (P D D) D) (E (P (P D D) D) D)))) D) (S (State.power 187 216 19 1 3) chunk509)) (E (P (P (P (P D D) (E (P (P (P D (E D (E (P D (E D D)) D))) D) D) (E (P (P (P D (E (P D (E (J 33 D) D)) D)) D) D) D))) D) (S (State.power 3179 3684 19 1 3) chunk510)) (E (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 43 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 45 D) D)) D) (E (J 51 D) D)) D) D) (E (J 69 D) D)) (E (J 81 D) D)) D) D) D)) D) (E (P D D) D))) (E (P D (E (P (P D (E (P D D) D)) D) D)) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk511 : (State.search 11 12 17 5).Closed :=
  checkCertificate_sound cert_chunk511 _ (by decide +kernel)

end OddValuation17
