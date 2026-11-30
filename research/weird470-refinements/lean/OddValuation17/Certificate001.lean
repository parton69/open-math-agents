import OddValuation17.Certificate000

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk8 : Certificate := (E (P (P (P (P (P (P D D) (E (P (P D D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P (P D (E (J 33 D) (E (J 35 D) D))) (E (J 35 D) (E (J 37 D) D))) D) D) (E (J 53 D) (E (J 57 D) D))) D) (E (P (P (P (P (P (P (P D D) (E (J 37 D) D)) (E (J 39 D) D)) D) D) (E (J 61 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 41 D) (E (J 43 D) D))) (E (J 45 D) (E (J 47 D) D))) D) D) (E (J 75 D) (E (J 87 D) D))) D) (E (J 227 D) (E (J 563 D) D))) (E (P (P (P (P (P (P (P (P (P (P D (E (J 39 D) D)) D) D) (E (J 47 D) D)) (E (J 53 D) D)) D) D) (E (J 101 D) D)) D) (E (J 877 D) D)) D))) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D (E (J 33 D) D)) (E (J 37 D) D)) D) D) (E (J 53 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 41 (P D (E D D))) D)) (E (J 47 D) D)) D) D) (E (J 79 D) D)) D) (E (J 251 D) D)) (E (P D (E (J 1391 D) D)) D))) D) (E (P (P D (E (P (P D D) (E (J 253 D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk8 : (State.power 1331 1464 13 2 3).Closed :=
  checkCertificate_sound cert_chunk8 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk9 : Certificate := (E (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) (E (P (P (P (P (P D (E D (E (J 31 D) D))) D) D) (E (J 41 D) (E (J 43 D) D))) D) (E (P (P (P (P (P D (E (J 33 D) D)) D) D) (E (J 45 D) D)) D) D))) (E (P (P (P (P (P (P (P D (E (J 33 D) (E (J 35 D) D))) (E (J 37 D) (E (J 37 D) D))) D) D) (E (J 53 D) (E (J 59 D) D))) D) (E (J 101 D) (E (J 139 D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 37 D) D)) (E (J 41 D) D)) D) D) (E (J 65 D) D)) D) (E (J 153 D) D)) D))) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D (E (J 33 D) D)) (E (J 35 D) D)) D) D) (E (J 53 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 41 D) D)) (E (J 45 D) D)) D) D) (E (J 75 D) D)) D) (E (J 229 D) (E (J 585 D) D))) (E (P D (E (J 929 D) D)) D))) D) (E (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 255 D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk9 : (State.power 14641 16105 13 1 3).Closed :=
  checkCertificate_sound cert_chunk9 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk10 : Certificate := (E (P (P (P D (E (P D (E (P (P D (E D (E (J 25 D) D))) D) (E (P (P D (E (J 25 D) D)) D) D))) (E (P (P D D) (E (P (P D (E (J 25 D) D)) D) D)) D))) D) (S (State.power 14641 16105 13 1 3) chunk9)) (E (P (P (P D (E (P D (E (P (P D (E D D)) D) D)) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P (P D (E D D)) D) D) (E (J 41 D) D)) D) D)) (E (P (P (P (P (P (P (P D (E (J 33 D) D)) (E (J 37 D) D)) D) D) (E (J 53 D) D)) D) (E (J 101 D) (E (J 139 D) D))) (E (P (P D D) (E (J 153 D) D)) D))) D) (E (P (P (P D (E (P (P D (E (J 53 D) D)) D) D)) (E (P (P (P D (E (J 77 D) D)) D) (E (J 231 D) D)) D)) D) D))) (E (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P (P D D) (E (P (P D (E (J 41 D) D)) D) D)) (E (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 101 D) D)) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk10 : (State.power 1 1 11 4 4).Closed :=
  checkCertificate_sound cert_chunk10 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk11 : Certificate := (E (P (P (P D (E (P D (E (P (P D (E D (E (J 25 D) (E (J 25 D) (E (J 25 D) D))))) D) (E (P (P D (E (J 25 D) (E (J 27 D) (E (J 27 D) D)))) D) (E (P (P D (E (J 25 D) (E (J 27 D) D))) D) (E (P (P D (E (J 25 D) D)) D) D))))) (E (P (P D D) (E (P (P D (E (J 25 D) (E (J 27 D) (E (J 27 D) D)))) D) (E (P (P D (E (J 27 D) (E (J 29 D) D))) D) (E (P (P D (E (J 27 D) D)) D) D)))) (E (P (P D D) (E (P (P D (E (J 25 D) (E (J 27 D) D))) D) (E (P (P D (E (J 27 D) D)) D) D))) (E (P (P D D) (E (P (P D (E (J 25 D) D)) D) D)) D))))) D) (E (P (S (State.search 1573 1862 17 3) chunk4) D) (E (P (S (State.search 20449 24339 17 3) chunk5) D) (S (State.power 121 133 13 3 3) chunk6)))) (E (P (P (P D (E (P D (E (P (P D (E D (E (J 25 D) (E (J 25 D) D)))) D) (E (P (P D (E (J 25 D) (E (J 27 D) D))) D) (E (P (P D (E (J 25 D) D)) D) D)))) (E (P (P D D) (E (P (P D (E (J 25 D) (E (J 27 D) D))) D) (E (P (P (P D D) (E (J 27 D) D)) D) D))) (E (P (P D D) (E (P (P D (E (J 25 D) D)) D) D)) D)))) D) (E (P (S (State.search 17303 20496 17 3) chunk7) D) (S (State.power 1331 1464 13 2 3) chunk8))) (S (State.power 1 1 11 4 4) chunk10)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk11 : (State.power 1 1 11 2 4).Closed :=
  checkCertificate_sound cert_chunk11 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk12 : Certificate := (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 35 D) (E (J 35 D) (E (J 35 D) (E (J 35 D) D))))) (E (J 37 D) (E (J 39 D) (E (J 39 D) (E (J 39 D) D))))) D) D) (E (P (P (P (P (P D D) (E (J 37 D) (E (J 39 D) (E (J 39 D) D)))) (E (J 41 D) (E (J 43 D) (E (J 43 D) D)))) D) D) (E (P (P (P (P (P D D) (E (J 37 D) (E (J 39 D) D))) (E (J 41 D) (E (J 43 D) D))) D) D) (E (P (P (P (P (P D D) (E (J 37 D) D)) (E (J 41 D) D)) D) D) D))))) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 39 D) (E (J 39 D) (E (J 39 D) D)))) (E (J 41 D) (E (J 43 D) (E (J 43 D) D)))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 41 D) (E (J 43 D) D))) (E (J 45 D) (E (J 47 D) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 41 D) D)) (E (J 45 D) D)) D) D) D)))) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 39 D) (E (J 39 D) D))) (E (J 41 D) (E (J 43 D) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 41 D) D)) (E (J 45 D) D)) D) D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 39 D) D)) (E (J 41 D) D)) D) D) D)) D) (E (P (P D (E (P D D) D)) D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk12 : (State.power 7 8 19 1 3).Closed :=
  checkCertificate_sound cert_chunk12 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk13 : Certificate := (P (P (P (P D (E (P D (E D (E (J 33 D) (E (J 33 D) (E (J 33 D) D))))) (E (P D (E (J 33 D) (E (J 33 D) (E (J 33 D) D)))) (E (P D (E (J 33 D) (E (J 33 D) D))) (E (P D (E (J 33 D) D)) D))))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 43 D) (E (J 45 D) (E (J 45 D) (E (J 45 D) D))))) (E (J 49 D) (E (J 51 D) (E (J 51 D) (E (J 51 D) D))))) D) D) (E (P (P (P (P (P (P (P D (E (J 39 D) (E (J 39 D) (E (J 39 D) D)))) D) D) (E (J 47 D) (E (J 49 D) (E (J 49 D) D)))) (E (J 53 D) (E (J 57 D) (E (J 57 D) D)))) D) D) (E (P (P (P (P (P (P (P D (E (J 39 D) (E (J 39 D) D))) D) D) (E (J 47 D) (E (J 51 D) D))) (E (J 53 D) (E (J 57 D) D))) D) D) (E (P (P (P (P (P (P (P D (E (J 39 D) D)) D) D) (E (J 47 D) D)) (E (J 53 D) D)) D) D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk13 : (State.search 119 144 23 3).Closed :=
  checkCertificate_sound cert_chunk13 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk14 : Certificate := (E (J 21 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 49 D) (E (J 51 D) (E (J 51 D) D)))) (E (J 53 D) (E (J 53 D) (E (J 53 D) D)))) D) (E (J 61 D) (E (J 63 D) (E (J 63 D) D)))) D) D) (E (J 87 D) (E (J 97 D) (E (J 97 D) D)))) (E (J 109 D) (E (J 125 D) (E (J 125 D) D)))) D) D) (E (J 1955 D) D))) (E (J 21 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 49 D) (E (J 51 D) D))) (E (J 53 D) (E (J 55 D) D))) D) (E (J 61 D) (E (J 63 D) D))) D) D) (E (J 89 D) (E (J 97 D) D))) (E (J 111 D) (E (J 127 D) D))) D) D) (E (J 2679 D) D))) (E (J 21 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 49 D) D)) (E (J 53 D) D)) D) (E (J 61 D) D)) D) D) (E (J 89 D) D)) (E (J 111 D) D)) D) D) (E (J 2733 D) D))) (E (J 21 (P (P (P D D) D) (E (J 2735 D) D))) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk14 : (State.power 119 144 19 2 2).Closed :=
  checkCertificate_sound cert_chunk14 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk15 : Certificate := (E (J 23 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) (E (J 53 D) (E (J 53 D) D)))) (E (J 55 D) (E (J 55 D) (E (J 55 D) D)))) D) (E (J 63 D) (E (J 65 D) (E (J 65 D) D)))) D) D) (E (J 93 D) (E (J 103 D) (E (J 103 D) D)))) (E (J 117 D) (E (J 135 D) (E (J 135 D) D)))) D) D)) (E (J 23 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) (E (J 55 D) D))) D) (E (J 59 D) (E (J 61 D) D))) (E (J 63 D) (E (J 65 D) D))) D) (E (J 75 D) (E (J 79 D) D))) D) D) (E (J 123 D) (E (J 141 D) D))) (E (J 169 D) (E (J 209 D) D))) D) D)) (E (J 23 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 77 D) D)) D) D) (E (J 125 D) D)) (E (J 173 D) D)) D) D)) (E (J 23 (P (P (P D (E (J 173 D) D)) D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk15 : (State.power 2023 2456 19 1 2).Closed :=
  checkCertificate_sound cert_chunk15 _ (by decide +kernel)

end OddValuation17
