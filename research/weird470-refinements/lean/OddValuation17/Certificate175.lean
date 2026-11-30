import OddValuation17.Certificate174

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1400 : Certificate := (E (P (P (P (P (S (State.search 143 168 23 5) chunk1370) D) (S (State.power 143 168 19 1 4) chunk1382)) (E (S (State.search 2431 3024 19 4) chunk1397) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 51 D) D)) D)) D) (E (P (P (P D (E (J 59 D) D)) (E (J 63 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 87 D) D)) (E (J 95 D) D)) D) (E (J 127 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 107 D) D)) (E (J 121 D) D)) D) (E (J 177 D) D)) D) D) (E (J 2033 D) D)) D)) D) D) (E (J 41 (P (P (P (P D D) (E (J 393 D) D)) D) (E (J 1687 D) D))) D)) D) (E (J 65 D) (E (J 81 D) D))) (E (P (P D D) (E (J 67 D) D)) D)))) D) (E (P (S (State.search 1859 2196 17 5) chunk1399) D) (E (P (P (P (P D D) (E (P (P D (E (J 35 D) D)) D) D)) (E (P (P (P (P D D) (E (J 47 D) D)) D) (E (J 81 D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1400 : (State.power 11 12 13 1 5).Closed :=
  checkCertificate_sound cert_chunk1400 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1401 : Certificate := (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P (P D D) (E (J 49 D) D)) D)) D) (E (P (P (P (P (P D (E (J 49 (P D D)) D)) D) (E (J 55 D) D)) (E (J 59 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 57 D) D)) D) (E (J 63 D) D)) (E (J 67 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 67 D) D)) D) D) (E (J 79 D) D)) D) (E (J 93 D) D)) (E (J 105 D) D)) D) (E (J 143 D) D)) D) D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1401 : (State.search 2299 2660 23 5).Closed :=
  checkCertificate_sound cert_chunk1401 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1402 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 51 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (P (P D (E (J 57 D) D)) D) D)) (E (P (P (P (P D D) (E (J 61 D) D)) D) (E (J 69 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 71 D) D)) D) (E (J 83 D) D)) (E (J 91 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 65 D) D)) D) D)) (E (P (P (P (P D D) (E (J 69 D) D)) D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) D) (E (J 101 D) D)) (E (J 113 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) D) D) (E (J 149 D) D)) D) (E (J 209 D) D)) (E (J 273 D) D)) D) (E (J 919 D) D))) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1402 : (State.search 47311 57456 29 4).Closed :=
  checkCertificate_sound cert_chunk1402 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1403 : Certificate := (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P (P D D) (E (P (P D (E (J 71 D) D)) D) D)) (E (P (P (P (P D D) (E (J 77 D) D)) D) (E (J 91 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 113 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 129 D) D)) D) (E (J 171 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) D) (E (J 191 D) D)) D) (E (J 305 D) D)) (E (J 463 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (J 149 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 125 D) D)) D) D) (E (J 177 D) D)) D) (E (J 271 D) D)) D)) D) (E (J 39 (P (P (P (P (P (P (P (P D D) (E (J 185 D) D)) D) D) (E (J 327 D) D)) D) (E (J 899 D) D)) (E (J 225275 D) D))) D)) D) D) (E (J 51 (P (P (P (P D (E (J 451 D) D)) D) D) (E (J 3035 D) D))) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1403 : (State.search 39083 47880 29 4).Closed :=
  checkCertificate_sound cert_chunk1403 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1404 : Certificate := (P (P (P (P (P D D) (E (P (P (P D (E (P D (E (P D D) D)) D)) D) D) D)) D) (E (P (S (State.search 2299 2660 23 5) chunk1401) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) (E (J 47 D) D)) (E (J 51 D) D)) D) D)) D) D) D)) D)) D) D) (E (P (P (S (State.search 47311 57456 29 4) chunk1402) D) D) D)) D) (E (P (P (P (P (S (State.search 39083 47880 29 4) chunk1403) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 423 D) D)) D) D) D)) D) (E (J 51 (P (P (P D D) D) (E (J 2323 D) D))) D)) (E (J 55 (P D D)) D)) D) (E (J 63 D) D)) D) D) (E (J 95 D) D)) (E (J 121 D) D)) D) D) D)) D) (E (P D D) D))) (E (P D (E (P D D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1404 : (State.search 121 133 17 6).Closed :=
  checkCertificate_sound cert_chunk1404 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1405 : Certificate := (E (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (P (P D (E (J 119 D) D)) D) D)) D)) D) (E (P (P (P (P D D) (E (P (P (P D D) (E (J 173 D) D)) D) D)) (E (P (P (P (P D D) (E (J 215 D) D)) D) (E (J 369 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (J 45 (P (P (P (P D (E (J 331 D) D)) D) D) (E (J 1505 D) D))) D)) (E (J 47 (P (P (P D (E (J 521 D) D)) D) D)) D)) D) (E (J 53 (P D D)) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (J 49 (P (P D (E (J 1145 D) D)) D)) D)) (E (J 53 (P D D)) D)) D) (E (J 61 D) D)) D) D) (E (J 91 D) D)) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1405 : (State.power 1573 1862 23 1 4).Closed :=
  checkCertificate_sound cert_chunk1405 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1406 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (P D D) D)) D) D)) (E (P (P (P D (E (P D D) D)) D) (E (J 47 (P (P D D) D)) D)) D)) D) (E (P (P (P (P (P D (E (J 49 (P D D)) D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 65 D) D)) D) (E (J 75 D) D)) (E (J 83 D) D)) D) (E (J 105 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 77 D) D)) D) (E (J 91 D) D)) (E (J 101 D) D)) D) (E (J 139 D) D)) D) D) (E (J 481 D) D)) D)) D) D) (E (J 39 (P (P (P (P (P (P (P (P D D) (E (J 153 D) D)) D) D) (E (J 241 D) D)) D) (E (J 459 D) D)) (E (J 937 D) D))) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1406 : (State.search 29887 37240 21 4).Closed :=
  checkCertificate_sound cert_chunk1406 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1407 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 55 D) D)) D) D)) (E (P (P (P (P D D) (E (J 59 D) D)) D) (E (J 67 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 69 D) D)) D) (E (J 81 D) D)) (E (J 89 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 109 D) D)) D) (E (J 139 D) D)) (E (J 165 D) D)) D) (E (J 289 D) D)) D) D) D)) (E (J 35 (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) D) D) (E (J 143 D) D)) D) (E (J 199 D) D)) (E (J 257 D) D)) D) (E (J 775 D) D))) D)) D) D) (E (J 51 (P (P (P D D) D) (E (J 1651 D) D))) D)) D) (E (J 93 D) (E (J 125 D) D))) (E (P (P (P D (E (J 61 D) D)) D) (E (J 135 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1407 : (State.power 1573 1862 17 1 4).Closed :=
  checkCertificate_sound cert_chunk1407 _ (by decide +kernel)

end OddValuation17
