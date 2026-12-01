import OddValuation17.Certificate119

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk960 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 113 D) (E (J 117 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 117 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) (E (J 121 D) (E (J 125 D) D))) D) D) (E (J 147 D) (E (J 153 D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 155 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk960 : (State.search 4945 6336 59 3).Closed :=
  checkCertificate_sound cert_chunk960 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk961 : Certificate := (P (P (P (P (P (P (S (State.search 4945 6336 59 3) chunk960) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 109 D) D)) D) (E (J 117 D) D)) D) D) (E (J 133 D) D)) (E (J 139 D) (E (J 143 D) D))) D) (E (J 159 D) (E (J 163 D) D))) D) D) (E (J 205 D) (E (J 217 D) D))) (E (J 231 D) (E (J 247 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 121 D) D)) D) D) (E (J 139 D) D)) (E (J 147 D) D)) D) (E (J 167 D) D)) D) D) (E (J 221 D) D)) (E (J 251 D) D)) D) D) D))) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) (E (J 161 D) D)) D) D) (E (J 193 D) (E (J 201 D) D))) (E (J 209 D) (E (J 219 D) D))) D) (E (J 253 D) (E (J 269 D) D))) D) D) (E (J 399 D) (E (J 447 D) D))) (E (J 513 D) (E (J 599 D) D))) D) D) (E (J 15185 D) D))) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) (E (J 211 D) D)) (E (J 231 D) D)) D) (E (J 285 D) D)) D) D) (E (J 487 D) D)) (E (J 663 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk961 : (State.search 4945 6336 47 3).Closed :=
  checkCertificate_sound cert_chunk961 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk962 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 85 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) (E (J 121 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 131 D) D)) D) D) (E (J 161 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) D) (E (J 125 D) D)) D) D) (E (J 143 D) D)) (E (J 151 D) D)) D) (E (J 173 D) D)) D) D) (E (J 231 D) D)) (E (J 263 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk962 : (State.search 212635 272592 53 3).Closed :=
  checkCertificate_sound cert_chunk962 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk963 : Certificate := (P (P (P (P (P (S (State.search 115 144 53 4) chunk958) D) D) (E (P (P (S (State.search 5405 6912 53 3) chunk959) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) (E (J 77 D) D)) (E (J 79 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 157 D) D)) (E (J 171 D) D)) D) D) D)) D) D) D))) D) (E (P (S (State.search 4945 6336 47 3) chunk961) D) (E (P (P (P (P (S (State.search 212635 272592 53 3) chunk962) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) D) D) (E (J 159 D) D)) D) (E (J 177 D) D)) D) D) (E (J 215 D) D)) (E (J 235 D) D)) D) (E (J 293 D) D)) D) D) (E (J 507 D) D)) (E (J 703 D) D)) D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk963 : (State.search 115 144 43 4).Closed :=
  checkCertificate_sound cert_chunk963 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk964 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) (E (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) (E (J 121 D) D))) D) (E (J 131 D) (E (J 135 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 135 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 125 D) (E (J 129 D) D))) D) (E (J 141 D) (E (J 145 D) D))) D) D) (E (J 177 D) (E (J 185 D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 125 D) D)) (E (J 131 D) D)) D) (E (J 147 D) D)) D) D) (E (J 187 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk964 : (State.search 4715 6048 59 3).Closed :=
  checkCertificate_sound cert_chunk964 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk965 : Certificate := (P (P (P (P (P (P (S (State.search 4715 6048 59 3) chunk964) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 123 D) D)) D) (E (J 135 D) D)) D) D) (E (J 155 D) (E (J 161 D) D))) (E (J 165 D) (E (J 171 D) D))) D) (E (J 191 D) (E (J 201 D) D))) D) D) (E (J 267 D) (E (J 287 D) D))) (E (J 311 D) (E (J 341 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 141 D) D)) D) D) (E (J 165 D) D)) (E (J 175 D) D)) D) (E (J 205 D) D)) D) D) (E (J 293 D) D)) (E (J 349 D) D)) D) D) D))) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 153 D) D)) D) D) (E (J 175 D) D)) D) (E (J 197 D) D)) D) D) (E (J 247 D) (E (J 259 D) D))) (E (J 273 D) (E (J 287 D) D))) D) (E (J 353 D) (E (J 381 D) D))) D) D) (E (J 719 D) (E (J 889 D) D))) (E (J 1185 D) (E (J 1783 D) D))) D)) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) D) D) (E (J 191 D) D)) D) (E (J 215 D) D)) D) D) (E (J 277 D) D)) (E (J 311 D) D)) D) (E (J 417 D) D)) D) D) (E (J 1057 D) D)) (E (J 2501 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk965 : (State.search 4715 6048 47 3).Closed :=
  checkCertificate_sound cert_chunk965 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk966 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 83 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 95 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 141 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) (E (J 129 D) D)) (E (J 135 D) D)) D) (E (J 153 D) D)) D) D) (E (J 197 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 217 D) D)) D) D) (E (J 315 D) D)) (E (J 381 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk966 : (State.search 193315 248112 53 3).Closed :=
  checkCertificate_sound cert_chunk966 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk967 : Certificate := (E (P (P (S (State.search 4715 6048 47 3) chunk965) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) D) D) D) (E (J 219 D) D)) D) D) (E (J 267 D) D)) D) (E (J 319 D) D)) D) D) (E (J 473 D) (E (J 519 D) D))) (E (J 579 D) (E (J 653 D) D))) D) (E (J 1113 D) (E (J 1471 D) D))) D)) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 249 D) D)) D) D) (E (J 311 D) D)) D) (E (J 383 D) D)) D) D) (E (J 633 D) D)) (E (J 833 D) D)) D) (E (J 2699 D) D))) D))) (E (P (P (P (P (P (S (State.search 193315 248112 53 3) chunk966) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 169 D) D)) D) D) (E (J 195 D) D)) D) (E (J 223 D) D)) D) D) (E (J 289 D) D)) (E (J 323 D) D)) D) (E (J 443 D) D)) D) D) (E (J 1235 D) D)) (E (J 3813 D) D))) D)) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 253 D) D)) D) D) (E (J 317 D) D)) D) (E (J 391 D) D)) D) D) (E (J 655 D) D)) (E (J 871 D) D)) D) (E (J 3143 D) D))) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk967 : (State.power 115 144 41 1 3).Closed :=
  checkCertificate_sound cert_chunk967 _ (by decide +kernel)

end OddValuation17
