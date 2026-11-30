import OddValuation17.Certificate066

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk536 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E D (E (J 39 D) D))) D) D) (E (P (P (P D (E (J 39 D) D)) D) D) D))) (E (P (P (P (P D (E (J 41 D) (E (J 43 D) D))) D) D) (E (J 53 D) (E (J 55 D) D))) (E (P (P (P (P (P D D) (E (J 43 D) D)) D) D) (E (J 55 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (P D D) D))) D) (E (J 51 D) (E (J 53 D) D))) (E (J 55 D) (E (J 57 D) D))) D) (E (J 65 D) (E (J 67 D) D))) D) D) (E (J 95 D) (E (J 107 D) D))) (E (J 121 D) (E (J 141 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 61 D) D)) D) (E (J 73 D) D)) D) D) (E (J 117 D) D)) (E (J 155 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk536 : (State.search 39083 47880 23 3).Closed :=
  checkCertificate_sound cert_chunk536 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk537 : Certificate := (E (P (P (P (P (P D D) D) (E (P (P (P D (E (P (P D D) (E (J 35 D) (E (J 37 D) D))) (E (P (P D D) (E (J 37 D) D)) D))) D) D) (E (P (P (P (P D (E D D)) (E (P (P D D) (E (J 39 D) D)) D)) D) D) D))) D) (E (P (S (State.search 39083 47880 23 3) chunk536) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 41 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E D D)) D) (E (J 47 D) D)) D) D) (E (J 61 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 61 D) D)) (E (J 65 D) D)) D) (E (J 77 D) D)) D) D) (E (J 129 D) D)) (E (J 179 D) D)) D) D) (E (J 25 D) D))) D) (E (P (P D (E (P (P D D) D) D)) D) D)))) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 41 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 43 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 47 D) D)) D) D) (E (J 63 D) D)) D)) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 55 D) D)) D) (E (J 63 D) D)) (E (J 67 D) D)) D) (E (J 81 D) D)) D) D) (E (J 141 D) D)) (E (J 201 D) D)) D)) (E (J 25 D) D))) D) (E (P (P (P D D) (E (J 27 D) D)) D) D))) (E (P (P D D) (E (P (P (P D D) (E (J 25 (P (P D (E (J 209 D) D)) D)) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk537 : (State.power 121 133 17 1 4).Closed :=
  checkCertificate_sound cert_chunk537 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk538 : Certificate := (E (P (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P D (E (J 45 D) (E (J 47 D) D))) (E (J 49 D) (E (J 49 D) D))) D) (E (J 55 D) (E (J 57 D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 47 D) D)) (E (J 51 D) D)) D) (E (J 59 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 51 D) (E (J 53 D) D))) (E (J 53 D) (E (J 55 D) D))) D) (E (J 63 D) (E (J 65 D) D))) D) D) (E (J 93 D) (E (J 101 D) D))) (E (P (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) (E (J 67 D) D)) D) D) (E (J 103 D) D)) D))) D) D) (E (P (P (P (P (P (P (P D (E (P (P D (E D D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 49 D) D)) (E (J 53 D) D)) D) (E (J 61 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 51 D) D)) D) (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 71 D) D)) D) D) (E (J 111 D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk538 : (State.power 1573 1862 23 1 3).Closed :=
  checkCertificate_sound cert_chunk538 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk539 : Certificate := (P (P (P (P (P (P D (E (P (P D D) (E (J 47 D) (E (J 49 D) D))) (E (P (P D D) (E (J 49 D) D)) D))) D) (E (P (P (P (P (P D (E (J 49 D) (E (J 51 D) D))) D) (E (J 55 D) (E (J 57 D) D))) (E (J 59 D) (E (J 61 D) D))) D) (E (P (P (P (P (P (P D D) (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 61 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 57 D) D)) D) D) (E (J 67 D) (E (J 69 D) D))) D) (E (J 77 D) (E (J 79 D) D))) (E (J 83 D) (E (J 89 D) D))) D) (E (J 107 D) (E (J 115 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) (E (J 83 D) D)) (E (J 91 D) D)) D) (E (J 121 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk539 : (State.search 29887 37240 31 3).Closed :=
  checkCertificate_sound cert_chunk539 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk540 : Certificate := (P (P (P (P (S (State.search 29887 37240 31 3) chunk539) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 65 D) (E (J 67 D) D))) D) D) (E (J 77 D) (E (J 81 D) D))) D) (E (J 91 D) (E (J 97 D) D))) (E (J 103 D) (E (J 109 D) D))) D) (E (J 139 D) (E (J 155 D) D))) D) D) (E (J 483 D) (E (J 939 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) (E (J 85 D) D)) D) (E (J 103 D) D)) (E (J 117 D) D)) D) (E (J 167 D) D)) D) D) (E (J 1083 D) D)) D))) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 111 D) D)) (E (J 119 D) D)) D) D) (E (J 155 D) (E (J 163 D) D))) D) D) (E (J 243 D) (E (J 273 D) D))) D) (E (J 459 D) (E (J 607 D) D))) (E (J 939 D) (E (J 2063 D) D)))) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 117 D) D)) D) D) (E (J 141 D) D)) (E (J 153 D) D)) D) D) (E (J 215 D) D)) D) D) (E (J 435 D) D)) D) (E (J 2753 D) D))) (E (J 41 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk540 : (State.search 29887 37240 23 3).Closed :=
  checkCertificate_sound cert_chunk540 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk541 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E D D)) D) D)) (E (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 65 D) D)) (E (J 69 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) (E (J 97 D) D)) (E (J 107 D) D)) D) (E (J 149 D) D)) D) D) D)) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 69 D) D)) D) D) (E (J 79 D) D)) D) D) (E (J 99 D) D)) D) (E (J 121 D) D)) (E (J 141 D) D)) D) (E (J 221 D) D)) D) D)) D)) D) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) (E (J 129 D) D)) D) D) (E (J 159 D) D)) (E (J 175 D) D)) D) D) (E (J 259 D) D)) D) D) (E (J 675 D) D)) D)) (E (J 47 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk541 : (State.search 567853 709422 23 3).Closed :=
  checkCertificate_sound cert_chunk541 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk542 : Certificate := (P (P (P (P (P (P (P (P (P D (E D (E (P D D) D))) D) (E (P (P (P D D) (E (J 55 D) (E (J 57 D) D))) D) (E (P (P (P (P D D) D) (E (J 57 D) D)) D) D))) (E (P (P (P (P (P D D) D) (E (J 59 D) (E (J 61 D) D))) D) (E (J 67 D) (E (J 69 D) D))) (E (P (P (P (P (P (P D (E D D)) D) D) (E (J 61 D) D)) D) (E (J 69 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) (E (J 73 D) D))) D) (E (J 81 D) (E (J 85 D) D))) (E (J 89 D) (E (J 95 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) (E (J 87 D) D)) (E (J 95 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) (E (J 89 D) D))) D) D) (E (J 109 D) (E (J 115 D) D))) D) (E (J 139 D) (E (J 151 D) D))) (E (J 165 D) (E (J 183 D) D))) D) (E (J 291 D) (E (J 365 D) D))) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) (E (J 95 D) D)) D) D) (E (J 123 D) D)) D) (E (J 163 D) D)) (E (J 199 D) D)) D) (E (J 411 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk542 : (State.search 26741 33516 31 3).Closed :=
  checkCertificate_sound cert_chunk542 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk543 : Certificate := (P (P (P (P (S (State.search 26741 33516 31 3) chunk542) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 107 D) (E (J 111 D) D))) D) D) (E (J 145 D) (E (J 155 D) D))) D) (E (J 201 D) (E (J 225 D) D))) (E (J 259 D) (E (J 305 D) D))) D) (E (J 777 D) (E (J 1735 D) D)))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 173 D) D)) D) (E (J 261 D) D)) (E (J 369 D) D)) D) (E (J 7217 D) D))) D))) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 105 D) D)) D) (E (J 111 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 137 D) D)) D) (E (J 149 D) D)) D) D) (E (J 175 D) D)) (E (J 187 D) D)) D) (E (J 223 D) D)) D) D) (E (J 329 D) D)) (E (J 401 D) D)) D) D) (E (J 1651 D) (E (J 3905 D) D)))) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 203 D) D)) D) D) (E (J 257 D) D)) (E (J 285 D) D)) D) (E (J 373 D) D)) D) D) (E (J 815 D) D)) (E (J 1469 D) D)) D)) (E (J 55 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk543 : (State.search 26741 33516 23 3).Closed :=
  checkCertificate_sound cert_chunk543 _ (by decide +kernel)

end OddValuation17
