import OddCofactor15.Certificate014
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk120 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 121 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 127 D) D)) D) D) (E (J 147 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) (E (J 167 D) D)) (E (J 179 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 161 D) D)) D) (E (J 179 D) D)) D) D) (E (J 221 D) D)) (E (J 241 D) D)) D) (E (J 301 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 177 D) D)) D) (E (J 199 D) D)) D) D) (E (J 251 D) D)) (E (J 277 D) D)) D) (E (J 361 D) D)) D) D) (E (J 755 D) D)) D)) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 221 D) D)) D) D) (E (J 269 D) D)) D) (E (J 319 D) D)) D) D) (E (J 477 D) D)) (E (J 583 D) D)) D) (E (J 1131 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk120 : (State.search 3875 4992 53 3).Closed :=
  checkCertificate_sound cert_chunk120 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk121 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 149 D) D)) D) (E (J 165 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 159 D) D)) D) (E (J 175 D) D)) D) D) (E (J 215 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 183 D) D)) D) (E (J 205 D) D)) D) D) (E (J 261 D) D)) (E (J 291 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 249 D) D)) D) (E (J 293 D) D)) D) D) (E (J 421 D) D)) (E (J 501 D) D)) D) (E (J 859 D) D)) D) D) D)) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 235 D) D)) D) D) (E (J 289 D) D)) D) (E (J 351 D) D)) D) D) (E (J 547 D) D)) (E (J 691 D) D)) D) (E (J 1623 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk121 : (State.search 3625 4680 59 3).Closed :=
  checkCertificate_sound cert_chunk121 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk122 : Certificate := (P (P (P (P (P (P (S (State.search 125 156 41 4) chunk117) D) (E (P (S (State.search 4625 5928 41 3) chunk119) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (S (State.search 3875 4992 53 3) chunk120) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 461 D) D)) D) D) (E (J 733 D) D)) D) (E (J 1317 D) D)) D) D)) D)) D) (E (J 87 (P (P (P (P (P D (E (J 873 D) D)) D) D) D) (E (J 4379 D) D))) D)) (E (J 95 (P (P D D) (E (J 26937 D) D))) D)) D) (E (J 127 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 3625 4680 59 3) chunk121) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 421 D) D)) D) D) (E (J 637 D) D)) D) (E (J 1033 D) D)) D) D)) D)) D) D) (E (J 87 (P (P (P (P (P D (E (J 1077 D) D)) D) D) D) (E (J 86127 D) D))) D)) D) (E (J 107 D) D)) (E (J 121 D) D)) D) (E (J 179 D) D)) D) D) (E (J 2041 D) D)) (E (J 31 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk122 : (State.search 125 156 29 4).Closed :=
  checkCertificate_sound cert_chunk122 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk123 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (P D D) D)) D) D)) (E (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 57 D) D)) D) (E (J 65 D) D)) (E (J 69 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 81 D) D)) D) (E (J 97 D) D)) (E (J 109 D) D)) D) (E (J 153 D) D)) D) D) D)) (E (J 31 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) (E (J 125 D) D)) (E (J 145 D) D)) D) (E (J 231 D) D)) D) D)) D)) D) D) (E (J 43 (P (P (P (P (P (P D D) (E (J 275 D) D)) D) D) (E (J 801 D) D)) D)) D)) D) (E (J 73 D) (E (J 89 D) D))) (E (J 129 D) (E (J 223 D) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk123 : (State.search 625 781 15 4).Closed :=
  checkCertificate_sound cert_chunk123 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk124 : Certificate := (E (J 13 (P (P (P (P (P (P (P (S (State.search 125 156 29 4) chunk122) D) D) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 113 D) D)) D) D) (E (J 135 D) D)) (E (J 147 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 395 D) D)) D) (E (J 1691 D) D))) (E (J 45 D) D))) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 347 D) D)) D) (E (J 439 D) D)) D) D) (E (J 805 D) D)) (E (J 1161 D) D)) D) (E (J 31753 D) D))) (E (J 81 D) D))) (E (J 109 D) (E (J 173 D) (E (J 179 D) D)))) D)) (E (J 13 (S (State.search 625 781 15 4) chunk123)) (E (J 13 (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (J 31 (P D D)) D)) D) D) (E (J 43 D) D)) D) (E (J 73 D) D)) (E (J 133 D) D)) D)) (E (J 13 (P (P (P (P D D) (E (J 73 D) D)) (E (J 133 D) D)) D)) (E (J 13 D) (E (J 13 D) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk124 : (State.power 1 1 5 3 4).Closed :=
  checkCertificate_sound cert_chunk124 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk125 : Certificate := (E (P (P (P D (E (P D D) (E (P D D) D))) (E (P (P (P D (E D (E (P D D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E D (E (J 33 D) D))) (E (J 35 D) (E (J 35 D) D))) D) D) (E (P (P (P (P D (E (J 33 D) D)) (E (J 37 D) D)) D) D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 35 D) D)) (E (J 37 D) D)) D) D) D)) D) D))) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 35 D) D)) (E (J 39 D) D)) D) D) D)) D) D)) D))) D) (E (P (P (P D (E (P (P D (E D D)) D) D)) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 39 D) D)) (E (J 43 D) D)) D) D) D)) D) D)) D)) D) (E (P D D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk125 : (State.power 1 1 13 1 5).Closed :=
  checkCertificate_sound cert_chunk125 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk126 : Certificate := (P (P (P (P D D) (E (P (P D D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P (P D (E D (E (P D D) D))) (E (P (P D D) (E (J 37 D) (E (J 39 D) D))) (E (P (P D D) (E (J 39 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 43 D) D)) D) D) (E (J 55 D) (E (J 59 D) D))) (E (J 63 D) (E (J 67 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 47 D) D)) D) D) (E (J 61 D) D)) (E (J 71 D) D)) D) D) D))) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 41 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 49 D) D)) D) D) (E (J 65 D) D)) (E (J 75 D) D)) D) D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk126 : (State.search 187 216 19 4).Closed :=
  checkCertificate_sound cert_chunk126 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk127 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 49 D) D)) (E (J 51 D) D)) D) (E (J 59 D) D)) D) D) (E (P (P (P D (E (J 63 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) (E (J 67 D) D)) D) D) (E (J 103 D) (E (J 115 D) D))) (E (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 117 D) D)) D))) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) (E (J 85 D) D)) D) (E (J 103 D) D)) (E (J 115 D) D)) D) (E (J 165 D) (E (J 187 D) D))) D) D) (E (J 1039 D) D))) (E (J 31 (P (P (P (P (P (P (P (P D (E (J 101 D) D)) D) (E (J 125 D) D)) (E (J 147 D) D)) D) (E (J 235 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk127 : (State.search 2717 3360 23 3).Closed :=
  checkCertificate_sound cert_chunk127 _ (by decide +kernel)

end OddCofactor15
