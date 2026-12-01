import OddValuation17.Certificate175

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1408 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 73 D) D)) D)) D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 87 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (P (P D (E (J 107 D) D)) D) D)) (E (P (P (P (P D D) (E (J 121 D) D)) D) (E (J 159 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 177 D) D)) D) (E (J 269 D) D)) (E (J 385 D) D)) D) D)) D) D) D)) D)) D) D) (S (State.power 1573 1862 23 1 4) chunk1405)) D) (E (S (State.search 29887 37240 21 4) chunk1406) (E (P (P D (E (J 43 D) D)) D) D))) (S (State.power 1573 1862 17 1 4) chunk1407)) D) (E (P (P (P (P D D) (E (P (P (P D D) (E (J 49 D) D)) D) D)) (E (P (P (P (P D D) (E (J 71 D) D)) D) (E (J 195 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1408 : (State.power 121 133 13 1 5).Closed :=
  checkCertificate_sound cert_chunk1408 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1409 : Certificate := (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) (E (P (P D D) D) D))) D) (S (State.power 11 12 19 1 5) chunk1358)) (E (S (State.search 187 216 19 5) chunk1364) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 61 D) D)) (E (J 65 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (P D (E (J 59 D) D)) D)) D) (E (P (P (P D (E (J 71 D) D)) (E (J 77 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) (E (J 109 D) D)) (E (J 125 D) D)) D) (E (J 185 D) D)) D) D) D)) D)) D) D) D)) D) (E (P (S (State.search 60401 73680 23 4) chunk1365) D) D)) D))) D) (S (State.power 11 12 13 1 5) chunk1400)) (E (P (P (S (State.search 121 133 17 6) chunk1404) D) (S (State.power 121 133 13 1 5) chunk1408)) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P D (E (P (P D D) D) D)) D) D)) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (J 39 D) D)) D) D)) (E (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 99 D) D)) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1409 : (State.power 1 1 11 1 6).Closed :=
  checkCertificate_sound cert_chunk1409 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1410 : Certificate := (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 57 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 61 (P D D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) (E (J 85 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 109 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) (E (J 95 D) D)) D) D) (E (J 125 D) D)) D) (E (J 163 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1410 : (State.search 4991 6144 37 4).Closed :=
  checkCertificate_sound cert_chunk1410 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1411 : Certificate := (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 67 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 71 D) D)) D) D) (E (J 83 D) D)) D) D) (E (J 105 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 75 D) D)) D) D) (E (J 89 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 107 D) D)) D) D) (E (J 143 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 93 D) D)) (E (J 99 D) D)) D) D) (E (J 121 D) D)) D) D) (E (J 169 D) D)) D) (E (J 253 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1411 : (State.search 4669 5760 37 4).Closed :=
  checkCertificate_sound cert_chunk1411 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1412 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) (E (J 161 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 149 D) D)) (E (J 163 D) D)) D) D) (E (J 235 D) D)) D) D) (E (J 527 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1412 : (State.search 144739 184320 43 3).Closed :=
  checkCertificate_sound cert_chunk1412 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1413 : Certificate := (P (P (P (P (P (S (State.search 144739 184320 43 3) chunk1412) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 141 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 317 D) D)) D) D) (E (J 1265 D) D))) D)) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 105 D) D)) D) (E (J 111 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 137 D) D)) D) (E (J 149 D) D)) D) D) (E (J 175 D) D)) (E (J 189 D) D)) D) (E (J 223 D) D)) D) D) (E (J 331 D) D)) (E (J 405 D) D)) D) D) (E (J 1723 D) D))) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1413 : (State.search 144739 184320 33 3).Closed :=
  checkCertificate_sound cert_chunk1413 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1414 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P (P D D) (E (P (P D (E (J 49 D) D)) D) D)) D)) D) (E (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) D) (E (J 55 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) D)) D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P D (E (P D D) D)) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 59 D) D)) D) D)) D)) D) D)) D) D) (E (P (P (S (State.search 4991 6144 37 4) chunk1410) D) D) D)) (E (P (P (P (S (State.search 4669 5760 37 4) chunk1411) D) D) (E (S (State.search 144739 184320 33 3) chunk1413) (E (P D D) D))) (E (P D (E (P D D) D)) D))) D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P D D) D) D)) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1414 : (State.search 7 8 23 6).Closed :=
  checkCertificate_sound cert_chunk1414 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1415 : Certificate := (P (P (P (P (P D D) (E (P (P D (E (P D D) D)) D) D)) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 61 D) D)) D) D) D)) D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 69 D) D)) D) D) (E (J 81 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) (E (J 95 D) D)) D) D) (E (J 123 D) D)) D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1415 : (State.search 133 160 37 5).Closed :=
  checkCertificate_sound cert_chunk1415 _ (by decide +kernel)

end OddValuation17
