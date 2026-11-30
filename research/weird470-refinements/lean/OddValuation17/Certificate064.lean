import OddValuation17.Certificate063

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk512 : Certificate := (E (P (P (P (P (P D D) (E (P (P (P D (E (J 39 D) (E (J 39 D) D))) D) D) (E (P (P (P D (E (J 41 D) (E (J 41 D) D))) D) D) (E (P (P (P D (E (J 41 D) D)) D) D) D)))) (E (P (P (P (P (P D D) (E (J 43 D) (E (J 43 D) (E (J 43 D) D)))) D) D) (E (J 53 D) (E (J 57 D) (E (J 57 D) D)))) (E (P (P (P (P (P D D) (E (J 45 D) (E (J 45 D) D))) D) D) (E (J 57 D) (E (J 61 D) D))) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 57 D) D)) D)))) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 41 D) (E (J 43 D) D))) D) D) (E (P (P (P (P D D) (E (J 43 D) D)) D) D) D))) (E (P (P (P (P (P D D) (E (J 45 D) (E (J 47 D) D))) D) D) (E (J 59 D) (E (J 63 D) D))) (E (P (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 49 D) D)) D) D) (E (J 65 D) D)) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 41 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E D D)) D) (E (J 45 D) D)) D) D) (E (J 61 D) D)) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk512 : (State.power 143 168 23 1 3).Closed :=
  checkCertificate_sound cert_chunk512 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk513 : Certificate := (P (P (P (P (P D (E (P D D) (E (P (P D (E D D)) D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 49 D) (E (J 49 D) D))) (E (J 51 D) (E (J 53 D) D))) D) (E (J 59 D) (E (J 61 D) (E (J 61 D) D)))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) (E (J 63 D) (E (J 65 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 51 D) D)) (E (J 53 D) D)) D) (E (J 63 D) D)) D) D) D)))) (E (P (P (P (P (P (P (P (P (P D (E (J 49 D) (E (J 49 D) D))) D) (E (J 53 D) (E (J 55 D) D))) (E (J 57 D) (E (J 59 D) D))) D) (E (J 67 D) (E (J 71 D) (E (J 71 D) D)))) D) D) (E (J 103 D) (E (J 115 D) (E (J 117 D) D)))) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 61 D) (E (J 63 D) D))) D) (E (J 73 D) (E (J 77 D) D))) D) D) (E (J 117 D) (E (J 133 D) D))) (E (P (P (P (P (P (P (P (P (P D (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 61 D) D)) D) (E (J 73 D) D)) D) D) (E (J 119 D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk513 : (State.search 2717 3360 29 3).Closed :=
  checkCertificate_sound cert_chunk513 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk514 : Certificate := (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) (E (J 63 D) D))) D) D) (E (J 71 D) (E (J 73 D) D))) D) D) (E (J 85 D) (E (J 89 D) D))) D) (E (J 103 D) (E (J 109 D) D))) (E (J 115 D) (E (J 123 (P D D)) D))) D) (E (J 165 D) (E (J 187 D) (E (J 187 D) D)))) D) D) (E (J 1039 D) D))) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 71 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 101 D) (E (J 105 D) D))) D) (E (J 125 D) (E (J 135 D) D))) (E (J 147 D) (E (J 161 D) D))) D) (E (J 235 D) (E (J 283 D) D))) D) D)) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 101 D) D)) D) (E (J 127 D) D)) (E (J 149 D) D)) D) (E (J 241 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk514 : (State.power 2717 3360 23 1 2).Closed :=
  checkCertificate_sound cert_chunk514 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk515 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E D (E (J 45 D) D))) (E (J 45 D) (E (J 47 D) D))) D) (E (P (P (P D (E (J 45 D) D)) (E (J 47 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) (E (J 57 D) D))) (E (J 59 D) (E (J 61 D) D))) D) (E (J 69 D) (E (J 73 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 75 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 63 D) (E (J 65 D) D))) (E (J 67 D) (E (J 71 D) D))) D) (E (J 83 D) (E (J 87 D) D))) D) D) (E (J 143 D) (E (J 167 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) (E (J 73 D) D)) D) (E (J 91 D) D)) D) D) (E (J 171 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk515 : (State.search 51623 64008 29 3).Closed :=
  checkCertificate_sound cert_chunk515 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk516 : Certificate := (E (P (P (P (P (S (State.search 51623 64008 29 3) chunk515) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 111 D) (E (J 115 D) D))) D) (E (J 141 D) (E (J 151 D) D))) (E (J 167 D) (E (J 185 D) D))) D) (E (J 293 D) (E (J 369 D) D))) D) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 103 D) D)) D) D) (E (J 139 D) D)) D) (E (J 189 D) D)) (E (J 239 D) D)) D) (E (J 623 D) D)) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) (E (J 45 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 51 D) D)) D) (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 71 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 63 D) D)) (E (J 69 D) D)) D) (E (J 83 D) D)) D) D) (E (J 145 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 75 D) D)) D) D) (E (J 89 D) D)) D) D) (E (J 111 D) D)) D) (E (J 143 D) D)) (E (J 171 D) D)) D) (E (J 305 D) D)) D) D)) D)) D) (E (P D D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk516 : (State.power 143 168 19 2 3).Closed :=
  checkCertificate_sound cert_chunk516 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk517 : Certificate := (P (P (P (P (P (P D (E (P D (E (J 45 D) (E (J 45 D) D))) (E (P D (E (J 45 D) D)) D))) D) (E (P (P (P (P D D) (E (J 51 D) (E (J 51 D) D))) (E (J 53 D) (E (J 55 D) D))) D) (E (P (P (P (P (P D (E D D)) D) (E (J 53 D) D)) (E (J 55 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 59 D) (E (J 61 D) D))) D) (E (J 67 D) (E (J 71 D) D))) (E (J 73 D) (E (J 77 D) D))) D) (E (J 91 D) (E (J 97 D) (E (J 97 D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) (E (J 73 D) D)) (E (J 79 D) (E (J 83 D) D))) D) (E (J 99 D) (E (J 107 D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 73 D) D)) (E (J 79 D) D)) D) (E (J 101 D) D)) D) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk517 : (State.search 2431 3024 31 3).Closed :=
  checkCertificate_sound cert_chunk517 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk518 : Certificate := (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) (E (J 77 D) D))) (E (J 77 D) (E (J 79 D) D))) D) (E (J 83 D) (E (J 85 D) D))) D) D) (E (J 93 D) (E (J 97 D) D))) (E (J 99 D) (E (J 103 D) D))) D) D) (E (J 123 D) (E (J 127 D) D))) D) D) (E (J 173 D) (E (J 187 D) D))) D) (E (J 259 D) (E (J 301 D) D))) (E (J 363 D) (E (J 461 D) (E (J 465 D) D)))) D) (E (J 5667 D) D))) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 121 D) D)) D) D) (E (J 157 D) D)) D) D) (E (J 251 D) (E (J 283 D) D))) D) (E (J 489 D) (E (J 659 D) D))) (E (J 1067 D) (E (J 2803 D) D)))) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) (E (J 123 D) D)) D) D) (E (J 159 D) D)) D) D) (E (J 255 D) D)) D) (E (J 507 D) D)) (E (J 1165 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk518 : (State.power 2431 3024 23 1 2).Closed :=
  checkCertificate_sound cert_chunk518 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk519 : Certificate := (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) (E (J 111 D) D))) (E (J 113 D) (E (J 115 D) D))) D) (E (J 117 D) (E (J 119 D) D))) (E (J 121 D) (E (J 123 D) D))) D) (E (J 127 D) (E (J 129 D) D))) D) D) D) (E (J 143 D) (E (J 147 D) D))) D) D) (E (J 163 D) (E (J 167 D) D))) D) (E (J 181 D) (E (J 185 D) D))) D) D) (E (J 221 D) (E (J 231 D) D))) (E (J 241 D) (E (J 255 D) D))) D) (E (J 303 D) (E (J 325 D) D))) D) D) (E (J 539 D) (E (J 629 D) D))) (E (J 767 D) (E (J 979 D) D))) D) D)) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) D) D) D) D) D) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 171 D) D)) (E (J 177 D) D)) D) (E (J 191 D) D)) D) D) D) (E (J 231 D) D)) D) D) (E (J 285 D) D)) D) (E (J 343 D) D)) D) D) (E (J 533 D) D)) (E (J 667 D) D)) D) (E (J 1497 D) D)) D)) (E (J 63 (P (P (P (P (P (P D D) (E (J 575 D) D)) (E (J 735 D) D)) D) (E (J 1887 D) D)) D)) (E (J 63 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk519 : (State.power 2431 3024 19 1 2).Closed :=
  checkCertificate_sound cert_chunk519 _ (by decide +kernel)

end OddValuation17
