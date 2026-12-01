import OddCofactor15.Certificate015
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk128 : Certificate := (P (P (P (P (P (P D (E D (E (P D (E D D)) D))) D) D) (E (P (P (P (P (P D D) (E (P (P (P D (E (J 39 D) D)) D) D) (E (P (P D D) D) D))) (E (P (P (P (P (P D D) (E (J 43 D) D)) D) D) (E (J 53 D) (E (J 57 D) D))) (E (P (P (P (P D (E (J 45 D) D)) D) D) (E (J 57 D) D)) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 41 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 59 D) D)) D)) D) D) D))) D) (E (P (S (State.search 2717 3360 23 3) chunk127) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 45 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 69 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 63 D) D)) (E (J 67 D) D)) D) (E (J 83 D) D)) D) D) (E (J 143 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) D) (E (J 141 D) D)) (E (J 167 D) D)) D) (E (J 293 D) D)) D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk128 : (State.search 143 168 19 4).Closed :=
  checkCertificate_sound cert_chunk128 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk129 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 45 D) D)) D)) D) (E (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) (E (J 73 D) D)) D) (E (J 91 D) (E (J 97 D) D))) D) D) (E (P (P (P (P D D) (E (J 99 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) (E (J 87 D) D)) D) (E (J 113 D) (E (J 123 D) D))) D) D) (E (J 265 D) (E (J 363 D) D))) (E (P (P (P (P (P (P D (E (J 97 D) D)) D) (E (J 129 D) D)) D) D) (E (J 383 D) D)) D))) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 93 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 173 D) D)) D) (E (J 259 D) D)) (E (J 363 D) D)) D) (E (J 5665 D) D))) (E (J 39 (P (P (P (P D (E (J 251 D) D)) D) (E (J 489 D) D)) (E (J 1067 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk129 : (State.search 2431 3024 23 3).Closed :=
  checkCertificate_sound cert_chunk129 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk130 : Certificate := (E (P (P (S (State.search 2431 3024 23 3) chunk129) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 143 D) D)) D) D) (E (J 163 D) D)) D) (E (J 181 D) D)) D) D) (E (J 221 D) D)) (E (J 241 D) D)) D) (E (J 303 D) D)) D) D) (E (J 539 D) D)) (E (J 767 D) D)) D) D)) (E (J 63 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 51 D) D)) D)) D) (E (P (P (P (P D D) (E (J 61 D) D)) (E (J 65 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 87 D) D)) (E (J 97 D) D)) D) (E (J 129 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 107 D) D)) (E (J 123 D) D)) D) (E (J 179 D) D)) D) D) (E (J 2035 D) D)) D)) D) D) (E (J 41 (P (P (P (P (P (P D (E (J 203 D) D)) D) D) (E (J 395 D) D)) D) (E (J 1687 D) D))) D)) D) (E (J 65 D) D)) (E (P D (E (J 67 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk130 : (State.power 143 168 17 1 3).Closed :=
  checkCertificate_sound cert_chunk130 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk131 : Certificate := (P (P (P (P (P (P D (E (P D (E (P (P D D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 49 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 49 D) D)) D) (E (J 55 D) D)) D) D) (E (J 77 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E D D)) D)) D) (E (P (P (P (P D D) (E (J 49 D) D)) (E (J 53 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 65 D) D)) (E (J 71 D) D)) D) (E (J 87 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 67 D) D)) D) (E (J 77 D) D)) (E (J 85 D) D)) D) (E (J 107 D) D)) D) D) (E (J 241 D) D)) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 117 D) D)) D) D) (E (J 161 D) D)) D) (E (J 235 D) D)) (E (J 319 D) D)) D) (E (J 1779 D) D))) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk131 : (State.search 1859 2196 19 4).Closed :=
  checkCertificate_sound cert_chunk131 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk132 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 49 D) D)) D) D)) (E (P (P (P D (E (J 53 D) D)) D) (E (J 59 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 61 D) D)) D) (E (J 69 D) D)) (E (J 75 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 109 D) D)) (E (J 123 D) D)) D) (E (J 181 D) D)) D) D) D)) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) D) (E (J 111 D) D)) D) (E (J 141 D) D)) (E (J 169 D) D)) D) (E (J 297 D) D)) D) D)) D)) D) D) (E (J 45 (P (P (P (P (P (P (P D (E (J 219 D) D)) D) D) (E (J 373 D) D)) D) D) (E (J 3205 D) D))) D)) D) (E (J 77 D) (E (J 99 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk132 : (State.search 31603 39528 19 3).Closed :=
  checkCertificate_sound cert_chunk132 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk133 : Certificate := (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 49 D) D)) D) (E (J 55 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) (E (J 63 D) D)) D) D) (E (J 93 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 47 D) D)) D)) D) (E (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) (E (J 59 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 57 D) D)) D) D) (E (J 67 D) D)) D) (E (J 77 D) D)) (E (J 83 D) D)) D) (E (J 107 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 65 D) D)) D) D) (E (J 77 D) D)) D) (E (J 91 D) D)) (E (J 103 D) D)) D) (E (J 139 D) D)) D) D) (E (J 483 D) D)) D)) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P D (E (J 119 D) D)) D) D) (E (J 155 D) D)) D) D) (E (J 243 D) D)) D) (E (J 459 D) D)) (E (J 939 D) D))) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk133 : (State.search 1573 1862 19 4).Closed :=
  checkCertificate_sound cert_chunk133 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk134 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P D D) (E (J 55 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) (E (J 81 D) D)) (E (J 89 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 109 D) D)) D) (E (J 139 D) D)) (E (J 165 D) D)) D) (E (J 291 D) D)) D) D) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 107 D) D)) D) D) (E (J 145 D) D)) D) (E (J 201 D) D)) (E (J 259 D) D)) D) (E (J 777 D) D))) D)) D) D) (E (J 51 (P (P (P (P (P D (E (J 329 D) D)) (E (J 401 D) D)) D) D) (E (J 1651 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk134 : (State.search 26741 33516 23 3).Closed :=
  checkCertificate_sound cert_chunk134 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk135 : Certificate := (P (P (P (P (P D D) (E (P (P (P D D) (E (P (P D D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P D (E (P (P D D) (E (J 35 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) (E (P (P (P (P D (E (J 41 D) D)) D) D) (E (J 53 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 51 D) D)) (E (J 55 D) D)) D) (E (J 65 D) D)) D) D) (E (J 95 D) D)) (E (J 121 D) D)) D) D) D)) D) D)) D)) D) (E (P (P (S (State.search 1573 1862 19 4) chunk133) (E (P (P (S (State.search 26741 33516 23 3) chunk134) D) (E (J 93 D) (E (J 125 D) D))) (E (P (P D D) (E (J 135 D) D)) D))) D) (E (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 71 D) D)) D) (E (J 195 D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk135 : (State.search 121 133 13 5).Closed :=
  checkCertificate_sound cert_chunk135 _ (by decide +kernel)

end OddCofactor15
